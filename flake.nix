{
  description = "Crane: Rocq extraction to C++";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";
    flake-utils.url = "github:numtide/flake-utils";
  };

  outputs = {
    self,
    nixpkgs,
    flake-utils,
  }:
    flake-utils.lib.eachDefaultSystem (system: let
      pkgs = import nixpkgs {inherit system;};

      # The source requires OCaml >= 5.4 (it uses e.g. `Filename.temp_dir`
      # and `Dynarray`), but nixpkgs' prebuilt Rocq 9.1 is compiled with
      # OCaml 4.14.5.  A `.vo` file records the OCaml compiler that produced
      # it and Rocq refuses to load one produced by another compiler, so the
      # whole Rocq dependency graph must be rebuilt with the same modern
      # OCaml as the plugin.
      ocamlPkgs = pkgs.ocamlPackages;
      rocqCore = pkgs.rocqPackages.rocq-core.override {
        customOCamlPackages = ocamlPkgs;
      };

      # `rocq-core` installs only the `rocq` front end, while the Coq
      # libraries below build through `coq_makefile`.  That tool is a small
      # standalone generator: it writes a Makefile whose rules invoke
      # `$(COQBIN)rocq c` / `$(COQBIN)rocq dep`, so it can come from the
      # prebuilt 4.14 package without touching which compiler builds the
      # `.vo` files -- and the `rocq` it drives is the 5.5.2 one in `$out`.
      # `coq-version` is what `mkCoqPackages` reads to pick release versions.
      rocqCoreTools = pkgs.runCommand "rocq-${rocqCore.version}-tools" {
        version = rocqCore.version;
        passthru =
          rocqCore.passthru
          // {
            coq-version = rocqCore.version;
            ocamlPackages = ocamlPkgs;
          };
        meta = rocqCore.meta;
      } ''
        mkdir -p $out
        cp -a ${rocqCore}/. $out/
        chmod -R u+w $out
        for tool in coq_makefile coqdep coqdoc coq-tex; do
          ln -sf ${pkgs.coq_9_1}/bin/$tool $out/bin/$tool
        done
        # The generated hook appends `lib/coq/<major.minor>/user-contrib',
        # but the libraries below install into `lib/coq/<full version>'
        # (`9.1.1` here): the two spellings disagree, so every library of a
        # dependency went missing from `ROCQPATH'.  Glob the version instead.
        mkdir -p $out/nix-support
        cat > $out/nix-support/setup-hook <<'HOOK'
        addRocqPath () {
          for dir in "$1"/lib/coq/*/user-contrib; do
            if test -d "$dir"; then
              export ROCQPATH="''${ROCQPATH-}''${ROCQPATH:+:}$dir/"
            fi
          done
        }
        addEnvHooks "$targetOffset" addRocqPath
        HOOK
      '';

      # `dune`'s `(coq.pp ...)` stanza preprocesses `src/g_extraction.mlg`
      # with `coqpp`.  Expose only that one binary: putting the whole
      # `coq_9_1` package on PATH would also install its (OCaml 4.14)
      # `coqc`/`coqdep`, which dune would then prefer over the OCaml 5.5.2
      # `rocq` in `rocqCoreTools` and whose `-where` points at a `.vo`
      # tree this prover cannot load.
      coqpp = pkgs.runCommand "coqpp" {} ''
        mkdir -p $out/bin
        ln -s ${pkgs.coq_9_1}/bin/coqpp $out/bin/coqpp
      '';

      # `dune`'s Coq rules always look for an executable literally named
      # `coqc`.  `rocqCoreTools` only installs `rocq` (and a few support
      # tools), so provide a tiny `coqc` shim that delegates to the OCaml
      # 5.5.2 `rocq compile` front end.  This is what makes dune compile
      # `.v` files with the same runtime that the plugin links against.
      coqc = pkgs.runCommand "coqc-${rocqCore.version}" {} ''
        mkdir -p $out/bin
        cat > $out/bin/coqc <<'WRAP'
        #!/bin/sh
        exec ${rocqCoreTools}/bin/rocq compile "$@"
        WRAP
        chmod +x $out/bin/coqc
      '';

      # The theory libraries Crane depends on, rebuilt against `rocqCore`.
      rocqTheory = pkgs.mkCoqPackages rocqCoreTools;
    in {
      devShells.default = pkgs.mkShell {
        packages = [
          # Rocq runtime, built with the OCaml below so that the plugin can
          # link against it, and the theories the library depends on.
          rocqCoreTools
          rocqTheory.stdlib
          rocqTheory.ITree
          rocqTheory.ExtLib
          rocqTheory.paco

          # OCaml toolchain the extraction plugin is built with.  Kept at
          # `ocamlPkgs` so it matches the Rocq runtime above.
          ocamlPkgs.ocaml
          ocamlPkgs.dune_3
          ocamlPkgs.findlib

          # `coqpp` preprocesses `src/g_extraction.mlg`; it is a standalone
          # build-time frontend, so its own OCaml version is irrelevant.
          # (We expose only the `coqpp` binary via the `coqpp` wrapper above,
          # because the full `coq_9_1` package puts prebuilt-4.14
          # `coqc`/`coqdep` on PATH and dune then uses them instead of the
          # OCaml 5.5.2 tools in `rocqCoreTools`.)
          coqpp

          # The `coqc` wrapper above; dune invokes this when compiling `.v`
          # files, and it delegates to the OCaml 5.5.2 `rocq compile` front
          # end.
          coqc

          # Java toolchain the backend emits for.
          pkgs.jdk25
          pkgs.google-java-format

          # C++ toolchain, kept so the existing C++ tests still run.
          pkgs.clang
          pkgs.gcc
          pkgs.gnumake
          pkgs.bash
        ];

        # `dune` needs to find the Rocq theories installed by the packages
        # above.  The prover's own `addRocqPath` setup hook only looks in
        # `lib/coq/9.1/user-contrib`, but the libraries below install under
        # `lib/coq/9.1.1/user-contrib` (the full version, not major.minor), so
        # they never end up on ROCQPATH.  Add every version directory
        # explicitly, prepending so the rebuilt (OCaml 5.5.2) theories win over
        # any prebuilt ones still visible in the store.
        shellHook = ''
          for _theory in ${rocqTheory.stdlib} ${rocqTheory.ITree} ${rocqTheory.ExtLib} ${rocqTheory.paco}; do
            for _dir in "$_theory"/lib/coq/*/user-contrib; do
              if [ -d "$_dir" ]; then
                case ":''${ROCQPATH-}:" in
                  *":$_dir:"*) ;;
                  *) export ROCQPATH="$_dir''${ROCQPATH:+:$ROCQPATH}" ;;
                esac
              fi
            done
          done
          # Dune's Coq support resolves `(theories ...)` through COQPATH
          # rather than ROCQPATH, while the prover itself uses ROCQPATH.
          # Point both at the same rebuilt theories so `coqdep` and `rocq
          # compile` agree.
          export COQPATH="$ROCQPATH"
          export JAVA_HOME="${pkgs.jdk25}"
          echo "crane dev shell: rocq $(rocq --version 2>/dev/null | head -n1), ocaml $(ocaml -version), java $(java -version 2>&1 | head -n1)"
        '';
      };

      formatter = pkgs.alejandra;
    });
}

