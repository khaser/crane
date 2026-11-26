(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** {1 Java extraction driver}

    Renders the frozen functional Core of one extraction unit as a single
    Java compilation unit: the file's class holds one nested [static final]
    class per top-level module, each holding the [static] fields and methods
    of its declarations.  Only the subset of Core the baseline tests exercise
    is covered -- [bool] and [nat], matching, lets and the arithmetic
    builtins -- and anything else is reported as an error rather than
    rendered incorrectly. *)

(** Language descriptor for Java.  It supplies the file suffix, the reserved
    words and the naming of a module, so that the driver's file naming and
    the front end's descriptions agree with what {!write_unit} emits.  Its
    printers render through the same walk as {!write_unit}, at the name
    [Extracted], which is what a toplevel extraction shows. *)
val java_descr : 'context Backend.t

(** [write_unit (file, _, _) program] writes [program] as a Java compilation
    unit named after [file]'s basename -- the class it declares is that
    name -- or, when there is no file, prints the unit as the class
    [Extracted].  Under [CRANE_JAVA_DUMP] it first reports a one-line
    summary of each declaration, which is how a rejected shape is diagnosed. *)
val write_unit : string option * string option * Names.Id.t -> Core.Program.t -> unit

