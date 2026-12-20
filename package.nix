{
  lib,
  narra-src,
  pkgs,
}: let
  workspaceCrates = builtins.attrNames (import ./Cargo.nix {inherit pkgs;}).workspaceMembers;
  cargoNix = import ./Cargo.nix {
    inherit pkgs;
    defaultCrateOverrides =
      pkgs.defaultCrateOverrides
      // lib.genAttrs workspaceCrates (
        name: _:
          {
            RUSTC_BOOTSTRAP = 1;
          }
          // lib.optionalAttrs (name == "nox-project") {
            NARRA_SRC = narra-src;
          }
      );
  };
in
  cargoNix.workspaceMembers.nox.build.overrideAttrs (old: {
    name = "nox-${(lib.importTOML ./Cargo.toml).workspace.package.version}";

    # buildRustCrate's split "lib" output and the binary reference each other, a cycle Nix rejects
    outputs = ["out"];
    outputDev = ["out"];
    installPhase = ''
      runHook preInstall
      mkdir -p $out/bin
      cp -rP target/bin/* $out/bin/
      runHook postInstall
    '';

    meta =
      old.meta
      // {
        description = "Fast language server, linter, and formatter for Narra";
        homepage = "https://github.com/mzwing/nox";
        license = lib.licenses.mit;
        mainProgram = "nox";
        platforms = [
          "x86_64-linux"
          "aarch64-linux"
          "aarch64-darwin"
        ];
      };
  })
