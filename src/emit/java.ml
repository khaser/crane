(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Java extraction driver.

    Renders the frozen functional Core of one extraction unit as a single
    Java compilation unit.  The backend deliberately covers a small,
    well-understood subset of Core, the one the baseline tests exercise:

    - [Core.Type.Arrow] becomes a [static] method, a non-arrow
      [Core.Decl.Value] becomes a [static final] field;
    - [bool] and [nat] are mapped to [boolean] and [long];
    - [Core.Expr.Match] on [bool] or [nat] becomes an [if]/[else] chain;
    - the two-argument [Nat.eqb], [Nat.ltb], [Nat.leb], [Nat.add], [Nat.sub]
      and [Nat.mul] that typed mappings lower in the C++ backend become Java
      operators here instead;
    - anything else is rejected with an error rather than emitted
      incorrectly.

    Every top-level module of the program becomes a nested [static final]
    class of the file's class, named after the module path.  A global the
    unit declares is spelled bare inside its own class and qualified by the
    owning class anywhere else. *)

open Names

let sprintf = Printf.sprintf

(* -------------------------------------------------------------------- *)
(** Errors *)

let error fmt =
  Printf.ksprintf
    (fun msg -> CErrors.user_err Pp.(str ("Crane Java backend: " ^ msg)))
    fmt

let ref_string (r : GlobRef.t) = Pp.string_of_ppcmds (GlobRef.print r)

(* -------------------------------------------------------------------- *)
(** Identifiers *)

(** The Java keywords.  An identifier that collides with one of these gets an
    underscore appended. *)
let keyword_strings =
  [ "abstract"; "assert"; "boolean"; "break"; "byte"; "case"; "catch"; "char";
    "class"; "const"; "continue"; "default"; "do"; "double"; "else"; "enum";
    "extends"; "final"; "finally"; "float"; "for"; "goto"; "if"; "implements";
    "import"; "instanceof"; "int"; "interface"; "long"; "native"; "new";
    "package"; "private"; "protected"; "public"; "return"; "short"; "static";
    "strictfp"; "super"; "switch"; "synchronized"; "this"; "throw"; "throws";
    "transient"; "try"; "void"; "volatile"; "while"; "true"; "false"; "null" ]

let keywords : Id.Set.t =
  Id.Set.of_list (List.map Id.of_string keyword_strings)

(** [sanitize s] is [s] read as a legal Java identifier. *)
let sanitize (s : string) : string =
  let b = Buffer.create (String.length s) in
  String.iter
    (fun c ->
      let legal =
        (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')
        || (c >= '0' && c <= '9')
        || c = '_' || c = '$'
      in
      Buffer.add_char b (if legal then c else '_'))
    s;
  let s = Buffer.contents b in
  let s = if String.length s = 0 then "_" else s in
  let s = if s.[0] >= '0' && s.[0] <= '9' then "_" ^ s else s in
  if Id.Set.mem (Id.of_string s) keywords then s ^ "_" else s

let label_to_string (l : Label.t) = sanitize (Label.to_string l)

(** The Java spelling of a string literal. *)
let string_literal (s : string) : string =
  let b = Buffer.create (String.length s + 2) in
  Buffer.add_char b '"';
  String.iter
    (fun c ->
      match c with
      | '"' -> Buffer.add_string b "\\\""
      | '\\' -> Buffer.add_string b "\\\\"
      | '\n' -> Buffer.add_string b "\\n"
      | '\t' -> Buffer.add_string b "\\t"
      | '\r' -> Buffer.add_string b "\\r"
      | c when Char.code c < 32 || Char.code c > 126 ->
        Buffer.add_string b (sprintf "\\u%04x" (Char.code c))
      | c -> Buffer.add_char b c)
    s;
  Buffer.add_char b '"';
  Buffer.contents b

(** A name no other binding in scope has: [base], or [base1], [base2], ... *)
let uniquify (taken : string list) (names : string list) : string list =
  let used = Hashtbl.create 16 in
  List.iter (fun n -> Hashtbl.replace used n ()) taken;
  List.map
    (fun base ->
      let rec fresh i =
        let candidate = if i = 0 then base else base ^ string_of_int i in
        if Hashtbl.mem used candidate then fresh (i + 1)
        else begin
          Hashtbl.replace used candidate ();
          candidate
        end
      in
      fresh 0)
    names

(* -------------------------------------------------------------------- *)
(** Inductives and constructors *)

let ind_name (kn : MutInd.t) = Label.to_string (MutInd.label kn)

let is_bool_ind (kn : MutInd.t) = String.equal (ind_name kn) "bool"
let is_nat_ind (kn : MutInd.t) = String.equal (ind_name kn) "nat"

(** The inductive behind an inductive or constructor reference. *)
let ind_of_ref (r : GlobRef.t) : MutInd.t option =
  match r with
  | GlobRef.IndRef (ind, _) -> Some ind
  | GlobRef.ConstructRef ((ind, _), _) -> Some ind
  | _ -> None

(** The inductive and ordinal a constructor reference names. *)
let ctor_of_ref (r : GlobRef.t) : (MutInd.t * int) option =
  match r with
  | GlobRef.ConstructRef ((ind, _), j) -> Some (ind, j)
  | _ -> None

(* -------------------------------------------------------------------- *)
(** Core types *)

let rec strip_arrows (ty : Core.Type.t) =
  match ty with
  | Core.Type.Arrow {parameter; result} ->
    let parameters, result = strip_arrows result in
    (parameter :: parameters, result)
  | _ -> ([], ty)

(** The Java type of a Core type.  Only the types the backend maps natively
    have one. *)
let java_type_of (ty : Core.Type.t) : string =
  match ty with
  | Core.Type.Global_app {head = GlobRef.IndRef ((kn, _) as ind); _} ->
    if is_bool_ind kn then "boolean"
    else if is_nat_ind kn then "long"
    else error "no Java type for inductive %s" (Pp.string_of_ppcmds (GlobRef.print (GlobRef.IndRef ind)))
  | Core.Type.Global_app {head; _} ->
    error "no Java type for type reference %s" (Pp.string_of_ppcmds (GlobRef.print head))
  | Core.Type.String -> "String"
  | Core.Type.Arrow _ -> error "a function type has no Java type"
  | _ -> error "unsupported type shape"

(* -------------------------------------------------------------------- *)
(** Builtin operations

    A typed mapping lowers these in the C++ backend; Java emission runs
    directly on Core, and so spells them out itself. *)

type binop = Eq | Lt | Le | Add | Sub | Mul

let binop_of_label = function
  | "eqb" -> Some Eq
  | "ltb" -> Some Lt
  | "leb" -> Some Le
  | "add" | "plus" -> Some Add
  | "sub" | "minus" -> Some Sub
  | "mul" | "mult" -> Some Mul
  | _ -> None

let binop_type = function Eq | Lt | Le -> "boolean" | Add | Sub | Mul -> "long"

let binop_text (a : string) (b : string) = function
  | Eq -> sprintf "(%s == %s)" a b
  | Lt -> sprintf "(%s < %s)" a b
  | Le -> sprintf "(%s <= %s)" a b
  | Add -> sprintf "(%s + %s)" a b
  (* [Nat.sub] is truncated subtraction, which [Math.max] reproduces. *)
  | Sub -> sprintf "Math.max(0L, %s - %s)" a b
  | Mul -> sprintf "(%s * %s)" a b

(* -------------------------------------------------------------------- *)
(** Reference registry

    Each global the unit declares, with the class it lives in and the member
    it is spelled by.  Filled by a first walk over the whole program, so that
    a term may name a global declared later. *)

type ref_info = {path : string list; member : string; is_method : bool}

let registry : (GlobRef.t * ref_info) list ref = ref []

let register (r : GlobRef.t) (info : ref_info) =
  registry := (r, info) :: !registry

let lookup (r : GlobRef.t) : ref_info option =
  List.find_map
    (fun (r', info) ->
      if Environ.QGlobRef.equal Environ.empty_env r r' then Some info else None)
    !registry

(** The class the walk is emitting into, as a path of nested class names. *)
let current_path : string list ref = ref []

(** How a use of [info] is spelled from the current class. *)
let qualify (info : ref_info) =
  if info.path = !current_path then info.member
  else String.concat "." (info.path @ [info.member])

(* -------------------------------------------------------------------- *)
(** Environments

    A [env] lists the bindings in scope innermost first, so that a
    [Core.Expr.Bound_variable] of index [i] reads the [i]th element. *)

type env = string list

let nth_env (env : env) (index : int) : string =
  match List.nth_opt env (index - 1) with
  | Some name -> name
  | None -> error "a bound variable (index %d) has no binding in scope" index

let binder_base_name (i : int) (bn : Core.Binder_name.t) : string =
  match bn with
  | Core.Binder_name.Anonymous -> sprintf "x%d" i
  | Core.Binder_name.Source id | Core.Binder_name.Generated id ->
    sanitize (Id.to_string id)

(* -------------------------------------------------------------------- *)
(** Core expressions *)

let rec strip_wrappers (e : Core.Expr.t) : Core.Expr.t =
  match e with
  | Core.Expr.Coerce {value; _}
  | Core.Expr.Boxed_value {value; _}
  | Core.Expr.Lambda_group_barrier {value; _} ->
    strip_wrappers value
  | _ -> e

let is_statement (e : Core.Expr.t) : bool =
  match strip_wrappers e with
  | Core.Expr.Match _ | Core.Expr.Let _ -> true
  | _ -> false

(** The type an expression is naturally emitted at, for the cases no type
    annotation states. *)
let rec expr_type (e : Core.Expr.t) : string =
  match strip_wrappers e with
  | Core.Expr.Construct {constructor; _} -> (
    match ctor_of_ref constructor with
    | Some (kn, _) when is_bool_ind kn -> "boolean"
    | Some (kn, _) when is_nat_ind kn -> "long"
    | _ -> error "no Java type for constructor %s" (ref_string constructor))
  | Core.Expr.Numeral {inductive; _} -> (
    match ind_of_ref inductive with
    | Some kn when is_nat_ind kn -> "long"
    | _ -> error "no Java type for numeral %s" (ref_string inductive))
  | Core.Expr.String _ -> "String"
  | Core.Expr.Apply {callee = Core.Expr.Global use; arguments = [ _; _ ]} -> (
    match binop_of_label (Label.to_string (Base.Table.label_of_r use.Core.Global_use.callee)) with
    | Some op -> binop_type op
    | None -> error "no Java type for the result of %s" (ref_string use.Core.Global_use.callee))
  | Core.Expr.Let {body; _} -> expr_type body
  | Core.Expr.Match {branches; _} -> expr_type branches.(0).body
  | _ -> error "no Java type for this expression"

(** Is [e] simple enough to name twice without a temporary? *)
let is_atomic (e : Core.Expr.t) : bool =
  match strip_wrappers e with
  | Core.Expr.Bound_variable _ | Core.Expr.Global _ | Core.Expr.Numeral _
  | Core.Expr.String _ ->
    true
  | Core.Expr.Construct {arguments = []; _} -> true
  | _ -> false

(* -------------------------------------------------------------------- *)
(** Statements and expressions *)

type dst =
  | Return
  | Assign of string

let jty_or_fallback (ty : Core.Type.t) (e : Core.Expr.t) : string =
  match java_type_of ty with
  | jty -> jty
  | exception CErrors.UserError _ -> expr_type e

let rec value (env : env) (e : Core.Expr.t) : string =
  match e with
  | Core.Expr.Bound_variable {index; _} -> nth_env env index
  | Core.Expr.Global use -> (
    match lookup use.Core.Global_use.callee with
    | Some info when not info.is_method -> qualify info
    | Some info -> error "%s is a function and cannot be used as a value" (qualify info)
    | None ->
      error "the global %s is not declared by this unit" (ref_string use.Core.Global_use.callee))
  | Core.Expr.Apply {callee = Core.Expr.Global use; arguments = [ _; _ ]}
    when Option.has_some
           (binop_of_label (Label.to_string (Base.Table.label_of_r use.Core.Global_use.callee)))
    ->
    let op = Option.get (binop_of_label (Label.to_string (Base.Table.label_of_r use.Core.Global_use.callee))) in
    let arguments = match e with Core.Expr.Apply {arguments; _} -> arguments | _ -> assert false in
    let a = value env (List.nth arguments 0) in
    let b = value env (List.nth arguments 1) in
    binop_text a b op
  | Core.Expr.Apply {callee = Core.Expr.Global use; arguments} -> (
    let r = use.Core.Global_use.callee in
    match lookup r with
    | Some info when info.is_method ->
      let arguments = String.concat ", " (List.map (value env) arguments) in
      sprintf "%s(%s)" (qualify info) arguments
    | Some info -> error "%s is a value and cannot be applied" (qualify info)
    | None -> error "the global %s is not declared by this unit" (ref_string r))
  | Core.Expr.Apply {callee; _} ->
    error "application of a non-global (%s): a beta redex survived normalization"
      (match callee with Core.Expr.Lambda _ -> "a lambda" | _ -> "an expression")
  | Core.Expr.Construct {constructor; arguments = []; _} -> (
    match ctor_of_ref constructor with
    | Some (kn, j) when is_bool_ind kn ->
      if j = 1 then "true" else if j = 2 then "false" else error "bool has %d constructors" j
    | Some (kn, j) when is_nat_ind kn ->
      if j = 1 then "0L" else error "the successor of nat takes an argument"
    | _ -> error "unsupported constructor %s" (ref_string constructor))
  | Core.Expr.Construct {constructor; arguments = [ argument ]; _} -> (
    match ctor_of_ref constructor with
    | Some (kn, j) when is_nat_ind kn && j = 2 ->
      (* Collapse chains of successors into a direct constant *)
      let rec count_succs e acc =
        match strip_wrappers e with
        | Core.Expr.Construct {constructor = c; arguments = [ arg ]; _} ->
          (match ctor_of_ref c with
           | Some (k, 2) when is_nat_ind k -> count_succs arg (acc + 1)
           | _ -> None)
        | _ -> Some acc
      in
      (match count_succs e 1 with
       | Some total -> (string_of_int total) ^ "L"
       | None -> sprintf "(%s + 1L)" (value env argument))
    | _ -> error "unsupported constructor %s" (ref_string constructor))
  | Core.Expr.Construct {constructor; _} ->
    error "unsupported constructor %s" (ref_string constructor)
  | Core.Expr.Numeral {inductive; value = n} -> (
    match ind_of_ref inductive with
    | Some kn when is_nat_ind kn -> Z.to_string n ^ "L"
    | _ -> Z.to_string n)
  | Core.Expr.String s -> string_literal (Pstring.to_string s)
  | Core.Expr.Coerce {value = v; _}
  | Core.Expr.Boxed_value {value = v; _}
  | Core.Expr.Lambda_group_barrier {value = v; _} ->
    value env v
  | Core.Expr.Match _ -> error "a match is emitted as a statement, not a value"
  | Core.Expr.Let _ -> error "a let is emitted as a statement, not a value"
  | Core.Expr.Lambda _ -> error "a lambda is emitted as a method, not a value"
  | Core.Expr.Fixpoint _ | Core.Expr.Cofixpoint _ ->
    error "a local fixpoint has no Java counterpart"
  | Core.Expr.Runtime_error _ -> error "a runtime error has no Java counterpart"
  | Core.Expr.Erased_value _ -> error "an erased value has no Java counterpart"
  | Core.Expr.Axiom_value _ -> error "an axiom value has no Java counterpart"
  | Core.Expr.Tuple _ -> error "tuples have no Java counterpart"
  | Core.Expr.Persistent_array _ -> error "persistent arrays have no Java counterpart"
  | Core.Expr.UInt63 _ -> error "UInt63 has no Java counterpart here"
  | Core.Expr.Float64 _ -> error "Float64 has no Java counterpart here"

(** Emit [e] as a statement whose value is returned or assigned to [dst]. *)
and emit_into (o : Buffer.t) (env : env) ~(dst : dst) (e : Core.Expr.t) : unit =
  match e with
  | Core.Expr.Coerce {value; _}
  | Core.Expr.Boxed_value {value; _}
  | Core.Expr.Lambda_group_barrier {value; _} ->
    emit_into o env ~dst value
  | Core.Expr.Let {binder; binder_type; value = bound; body; _} ->
    let name = uniquify env [ binder_base_name 0 binder ] |> List.hd in
    let jty = jty_or_fallback binder_type bound in
    if is_statement bound then begin
      Buffer.add_string o (sprintf "%s %s;\n" jty name);
      emit_into o env ~dst:(Assign name) bound
    end
    else Buffer.add_string o (sprintf "final %s %s = %s;\n" jty name (value env bound));
    emit_into o (name :: env) ~dst body
  | Core.Expr.Match {scrutinee; branches; _} ->
    let sv = emit_scrutinee o env scrutinee in
    emit_match o env ~dst sv (Array.to_list branches)
  | _ -> (
    match dst with
    | Return -> Buffer.add_string o (sprintf "return %s;\n" (value env e))
    | Assign name -> Buffer.add_string o (sprintf "%s = %s;\n" name (value env e)))

(** Bind the scrutinee to a temporary unless it is already simple, and
    return the expression the branches test. *)
and emit_scrutinee (o : Buffer.t) (env : env) (e : Core.Expr.t) : string =
  if is_atomic e then value env e
  else begin
    let name = uniquify env [ "scrutinee" ] |> List.hd in
    let jty = expr_type e in
    if is_statement e then begin
      Buffer.add_string o (sprintf "%s %s;\n" jty name);
      emit_into o env ~dst:(Assign name) e
    end
    else Buffer.add_string o (sprintf "final %s %s = %s;\n" jty name (value env e));
    name
  end

and emit_match (o : Buffer.t) (env : env) ~(dst : dst) (sv : string)
    (branches : Core.Match.Branch.t list) : unit =
  let use_else = exhaustive_last branches in
  let rec go = function
    | [] -> Buffer.add_string o "throw new IllegalStateException(\"unreachable\");\n"
    | [ branch ] when use_else || is_catch_all branch.Core.Match.Branch.pattern ->
      emit_branch o env ~dst sv branch
    | [ branch ] ->
      Buffer.add_string o (sprintf "if (%s) {\n" (condition sv branch.Core.Match.Branch.pattern));
      emit_branch o env ~dst sv branch;
      Buffer.add_string o "} else {\n";
      Buffer.add_string o "  throw new IllegalStateException(\"unreachable\");\n";
      Buffer.add_string o "}\n"
    | branch :: rest when is_catch_all branch.Core.Match.Branch.pattern -> emit_branch o env ~dst sv branch
    | branch :: rest ->
      Buffer.add_string o (sprintf "if (%s) {\n" (condition sv branch.Core.Match.Branch.pattern));
      emit_branch o env ~dst sv branch;
      Buffer.add_string o "} else {\n";
      go rest;
      Buffer.add_string o "}\n"
  in
  go branches

and emit_branch (o : Buffer.t) (env : env) ~(dst : dst) (sv : string)
    (branch : Core.Match.Branch.t) : unit =
  emit_into o (branch_env env sv branch) ~dst branch.Core.Match.Branch.body

(** A branch whose pattern matches everything is the [else] of the chain. *)
and is_catch_all (p : Core.Pattern.t) : bool =
  match p with
  | Core.Pattern.Wildcard | Core.Pattern.Bound_variable _ -> true
  | Core.Pattern.Tuple ps -> List.for_all is_catch_all ps
  | Core.Pattern.Constructor _ -> false

(** Do the branches test every constructor of [bool] or [nat], so that the
    last one can be emitted as the [else]? *)
and exhaustive_last (branches : Core.Match.Branch.t list) : bool =
  let constructors =
    List.filter_map
      (fun (branch : Core.Match.Branch.t) ->
        match branch.Core.Match.Branch.pattern with
        | Core.Pattern.Constructor {constructor; _} -> ctor_of_ref constructor
        | _ -> None)
      branches
  in
  match constructors with
  | [ (k1, _); (k2, _) ] ->
    Environ.QMutInd.equal Environ.empty_env k1 k2 && (is_bool_ind k1 || is_nat_ind k1)
  | _ -> false

and condition (sv : string) (p : Core.Pattern.t) : string =
  match p with
  | Core.Pattern.Constructor {constructor; _} -> (
    match ctor_of_ref constructor with
    | Some (kn, 1) when is_bool_ind kn -> sprintf "(%s)" sv
    | Some (kn, 2) when is_bool_ind kn -> sprintf "(!%s)" sv
    | Some (kn, 1) when is_nat_ind kn -> sprintf "(%s <= 0L)" sv
    | Some (kn, 2) when is_nat_ind kn -> sprintf "(%s > 0L)" sv
    | _ -> error "no Java test for constructor %s" (ref_string constructor))
  | Core.Pattern.Wildcard | Core.Pattern.Bound_variable _ -> "true"
  | Core.Pattern.Tuple _ -> error "a tuple pattern has no Java test"

(** The environment a branch's body is emitted in, innermost first.  The
    binders are given outermost first and index [1] reads the last of them,
    so they are reversed and put in front of the enclosing environment, which
    the body's index [n + 1] reads past [n] binders.  A [nat] successor's
    field denotes the predecessor of the scrutinee. *)
and branch_env (env : env) (sv : string) (branch : Core.Match.Branch.t) : env =
  let binders = List.rev branch.Core.Match.Branch.binders in
  let names =
    uniquify env
      (List.mapi (fun i (bn, _) -> binder_base_name i bn) binders)
    |> Array.of_list
  in
  ( match branch.Core.Match.Branch.pattern with
  | Core.Pattern.Constructor {constructor; fields = [ field ]} -> (
    match (ctor_of_ref constructor, field) with
    | Some (kn, 2), Core.Pattern.Bound_variable i when is_nat_ind kn
                                                    && i >= 1
                                                    && i <= Array.length names ->
      names.(i - 1) <- sprintf "(%s - 1L)" sv
    | _ -> ())
  | _ -> () );
  Array.to_list names @ env

(* -------------------------------------------------------------------- *)
(** Declarations *)

let member_name (r : GlobRef.t) = label_to_string (Base.Table.label_of_r r)

(** Whether [r] is one of the builtin [nat] operations this backend spells
    as a Java operator ([==], [<], [<=], [+], [Math.max], [*]).  Their Core
    declarations carry [Runtime_error] bodies (or, for [ltb], a lambda whose
    body the [emit_method] special-case rewrites), so they must not be emitted
    as declarations of their own; they are still registered, so uses of them
    can be recognized as operators. *)
let is_binop_entity (r : GlobRef.t) =
  Option.has_some
    (binop_of_label (Label.to_string (Base.Table.label_of_r r)))

(** Peel the arrows of [ty] together with the lambdas of [body], giving the
    method's parameters in order, its result type and its body. *)
let peel_signature (ty : Core.Type.t) (body : Core.Expr.t) =
  let rec go acc ty body =
    match ty with
    | Core.Type.Arrow {parameter; result} -> (
      match strip_wrappers body with
      | Core.Expr.Lambda {parameter = bn; body; _} ->
        go ((bn, parameter) :: acc) result body
      | body -> go ((Core.Binder_name.Anonymous, parameter) :: acc) result body)
    | result -> (List.rev acc, result, strip_wrappers body)
  in
  go [] ty body

let emit_method (o : Buffer.t) (entity : GlobRef.t) (body : Core.Expr.t)
    (ty : Core.Type.t) : unit =
  let parameters, result, body = peel_signature ty body in
  let names =
    uniquify []
      (List.mapi (fun i (bn, _) -> binder_base_name i bn) parameters)
  in
  let arguments =
    String.concat ", "
      (List.map2 (fun name (_, ty) -> sprintf "%s %s" (java_type_of ty) name) names parameters)
  in
  Buffer.add_string o
    (sprintf "static %s %s(%s) {\n" (java_type_of result) (member_name entity) arguments);
  ( match strip_wrappers body with
  | Core.Expr.Global use -> (
    match
      binop_of_label
        (Label.to_string (Base.Table.label_of_r use.Core.Global_use.callee))
    with
    | Some op when List.length names >= 2 ->
      Buffer.add_string o (sprintf "return %s;\n" (binop_text (List.nth names 0) (List.nth names 1) op))
    | _ -> emit_into o (List.rev names) ~dst:Return body )
  | _ -> emit_into o (List.rev names) ~dst:Return body );
  Buffer.add_string o "}\n"

let emit_definition (o : Buffer.t) (entity : GlobRef.t) (body : Core.Expr.t)
    (ty : Core.Type.t) : unit =
  let parameters, result = strip_arrows ty in
  if parameters <> [] then emit_method o entity body ty
  else begin
    let name = member_name entity in
    let jty = java_type_of result in
    if is_statement body then begin
      Buffer.add_string o (sprintf "static final %s %s;\n" jty name);
      Buffer.add_string o "static {\n";
      emit_into o [] ~dst:(Assign name) body;
      Buffer.add_string o "}\n"
    end
    else Buffer.add_string o (sprintf "static final %s %s = %s;\n" jty name (value [] body))
  end

let emit_decl (o : Buffer.t) (path : string list) (d : Core.Decl.t) : unit =
  current_path := path;
  match d with
  | Core.Decl.Value {entity; body; type_} ->
    if not (is_binop_entity entity) then emit_definition o entity body type_
  | Core.Decl.Recursive_group definitions ->
    Core.Nonempty.iter
      (fun (definition : Core.Recursion.Definition.t) ->
        if not (is_binop_entity definition.entity) then
          emit_method o definition.entity definition.body definition.type_)
      definitions
  | Core.Decl.Inductive _ ->
    (* [bool] and [nat] are mapped natively; a declaration is not emitted for
       them, and any other inductive a type mentions is rejected there. *)
    ()
  | Core.Decl.Type_alias _ -> ()

(* -------------------------------------------------------------------- *)
(** Structures *)

let rec emit_structure (o : Buffer.t) (path : string list)
    (items : Core.Module.Structure.t) : unit =
  List.iter
    (fun (lbl, (item : Core.Module.Structure_item.t)) ->
      match item with
      | Core.Module.Structure_item.Declaration declaration ->
        emit_decl o path declaration
      | Core.Module.Structure_item.Module {expr = Core.Module.Expr.Structure {items = sub; _}; _} ->
        let name = label_to_string lbl in
        Buffer.add_string o (sprintf "static final class %s {\n" name);
        emit_structure o (path @ [ name ]) sub;
        Buffer.add_string o "}\n"
      | Core.Module.Structure_item.Module _ ->
        error "a module alias has no Java counterpart (%s)" (label_to_string lbl)
      | Core.Module.Structure_item.Module_type _ -> ())
    items

let rec iter_structure (f : string list -> Core.Decl.t -> unit) (path : string list)
    (items : Core.Module.Structure.t) : unit =
  List.iter
    (fun (lbl, (item : Core.Module.Structure_item.t)) ->
      match item with
      | Core.Module.Structure_item.Declaration declaration -> f path declaration
      | Core.Module.Structure_item.Module {expr = Core.Module.Expr.Structure {items = sub; _}; _} ->
        iter_structure f (path @ [ label_to_string lbl ]) sub
      | Core.Module.Structure_item.Module _ | Core.Module.Structure_item.Module_type _ -> ())
    items

(** The class a program element is emitted into: the file's class for the
    unit itself, a nested class named after the module path otherwise. *)
let module_class (mp : ModPath.t) : string =
  sanitize (ModPath.to_string mp)

let declare (path : string list) (d : Core.Decl.t) : unit =
  let declare_one entity ty =
    let parameters, _ = strip_arrows ty in
    register entity
      { path; member = member_name entity; is_method = parameters <> [] }
  in
  match d with
  | Core.Decl.Value {entity; type_; _} -> declare_one entity type_
  | Core.Decl.Recursive_group definitions ->
    Core.Nonempty.iter
      (fun (definition : Core.Recursion.Definition.t) ->
        declare_one definition.entity definition.type_)
      definitions
  | Core.Decl.Inductive _ | Core.Decl.Type_alias _ -> ()

(* -------------------------------------------------------------------- *)
(** Diagnostics *)

let rec summary (e : Core.Expr.t) : string =
  match e with
  | Core.Expr.Bound_variable {index; _} -> sprintf "bvar %d" index
  | Core.Expr.Global use -> sprintf "global %s" (ref_string use.Core.Global_use.callee)
  | Core.Expr.Apply {callee; arguments} ->
    sprintf "apply(%s; %d args)" (summary callee) (List.length arguments)
  | Core.Expr.Construct {constructor; arguments; _} ->
    sprintf "ctor %s(%d)" (ref_string constructor) (List.length arguments)
  | Core.Expr.Lambda _ -> "lambda"
  | Core.Expr.Let _ -> "let"
  | Core.Expr.Match {branches; _} -> sprintf "match(%d branches)" (Array.length branches)
  | Core.Expr.Numeral {value; _} -> sprintf "numeral %s" (Z.to_string value)
  | Core.Expr.String _ -> "string"
  | Core.Expr.Coerce _ -> "coerce"
  | Core.Expr.Boxed_value _ -> "boxed"
  | Core.Expr.Lambda_group_barrier _ -> "barrier"
  | Core.Expr.Fixpoint _ -> "fixpoint"
  | Core.Expr.Cofixpoint _ -> "cofixpoint"
  | Core.Expr.Runtime_error _ -> "runtime_error"
  | Core.Expr.Erased_value _ -> "erased_value"
  | Core.Expr.Axiom_value _ -> "axiom_value"
  | Core.Expr.Tuple _ -> "tuple"
  | Core.Expr.Persistent_array _ -> "persistent_array"
  | Core.Expr.UInt63 _ -> "uint63"
  | Core.Expr.Float64 _ -> "float64"

let dump (program : Core.Program.t) : string =
  let b = Buffer.create 4096 in
  List.iter
    (fun (mp, items) ->
      Buffer.add_string b (sprintf "module %s\n" (ModPath.to_string mp));
      iter_structure
        (fun _ d ->
          match d with
          | Core.Decl.Value {entity; body; type_} ->
            let parameters, _ = strip_arrows type_ in
            Buffer.add_string b
              (sprintf "  value %s : %d params = %s\n" (ref_string entity)
                 (List.length parameters) (summary body))
          | Core.Decl.Recursive_group definitions ->
            Core.Nonempty.iter
              (fun (definition : Core.Recursion.Definition.t) ->
                Buffer.add_string b
                  (sprintf "  recursive %s = %s\n" (ref_string definition.entity)
                     (summary definition.body)))
              definitions
          | Core.Decl.Inductive {entity; _} ->
            Buffer.add_string b (sprintf "  inductive %s\n" (MutInd.to_string entity))
          | Core.Decl.Type_alias {entity; _} ->
            Buffer.add_string b (sprintf "  type_alias %s\n" (ref_string entity)))
        [] items)
    program;
  Buffer.contents b

(* -------------------------------------------------------------------- *)
(** Rendering *)

let render (program : Core.Program.t) ~(top_name : string) : string =
  registry := [];
  current_path := [];
  List.iter
    (fun (mp, items) ->
      let name = module_class mp in
      let path = if String.equal name top_name then [] else [ name ] in
      iter_structure declare path items)
    program;
  let o = Buffer.create 4096 in
  Buffer.add_string o (sprintf "final class %s {\n" top_name);
  List.iter
    (fun (mp, items) ->
      let name = module_class mp in
      if String.equal name top_name then begin
        current_path := [];
        emit_structure o [] items
      end
      else begin
        Buffer.add_string o (sprintf "static final class %s {\n" name);
        current_path := [ name ];
        emit_structure o [ name ] items;
        Buffer.add_string o "}\n"
      end)
    program;
  Buffer.add_string o "}\n";
  Buffer.contents o

(** [write_unit (file, _, _) program] writes [program] to [file]. *)
let write_unit ((file, _, _) : string option * string option * Id.t)
    (program : Core.Program.t) : unit =
  if Sys.getenv_opt "CRANE_JAVA_DUMP" <> None then
    Feedback.msg_notice (Pp.str (dump program));
  match file with
  | None -> Feedback.msg_notice (Pp.str (render program ~top_name:"Extracted"))
  | Some file ->
    let top_name =
      let base = Filename.basename file in
      let base =
        if Filename.check_suffix base ".java" then Filename.chop_suffix base ".java"
        else base
      in
      sanitize base
    in
    let contents = render program ~top_name in
    let channel = open_out file in
    Fun.protect
      ~finally:(fun () -> close_out channel)
      (fun () -> output_string channel contents);
    (* Run formatter on generated Java file *)
    let fmt_cmd = Printf.sprintf "google-java-format -i %s" (Filename.quote file) in
    ignore (Sys.command fmt_cmd)

(* -------------------------------------------------------------------- *)
(** The backend descriptor *)

let pp_struct _context (program : Core.Program.t) =
  Pp.str (render program ~top_name:"Extracted")

let pp_hstruct _context (_ : Core.Program.t) = Pp.mt ()

let pp_decl _context ~module_:_ (_ : Core.Decl.t) =
  error "printing a declaration in isolation is not supported"

let preamble _id _comment _modules _unsafe = Pp.mt ()

let sig_preamble _id _comment _modules _unsafe = Pp.mt ()

let file_naming (mp : ModPath.t) = module_class mp

let java_descr : 'context Backend.t =
  {
    Backend.keywords;
    global_scope_keywords = Id.Set.empty;
    file_suffix = ".java";
    file_naming;
    preamble;
    pp_struct;
    pp_hstruct;
    sig_suffix = None;
    sig_preamble;
    pp_decl;
  }

