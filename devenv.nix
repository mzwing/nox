{
  inputs,
  pkgs,
  ...
}: {
  env.NARRA_SRC = "${inputs.narra-src}";

  languages.rust = {
    enable = true;
    channel = "nightly";
    components = [
      "rustc"
      "cargo"
      "clippy"
      "rustfmt"
      "rust-analyzer"
      "rust-src"
    ];
    cranelift.enable = pkgs.stdenv.hostPlatform.isLinux;
    mold.enable = pkgs.stdenv.hostPlatform.isLinux;
  };

  git-hooks.hooks = {
    alejandra = {
      enable = true;
      excludes = ["^Cargo\\.nix$"];
    };
    rustfmt.enable = true;
    clippy.enable = true;
  };

  packages = [
    inputs.nur-packages.packages.${pkgs.stdenv.hostPlatform.system}.narra
    pkgs.actionlint
    pkgs.alejandra
    pkgs.cargo-nextest
    pkgs.cargo-pretty
    pkgs.crate2nix
    pkgs.deadnix
    pkgs.sccache
    pkgs.shellcheck
    pkgs.shfmt
    pkgs.statix
  ];

  scripts.lint.exec = ''
    set -euo pipefail
    pids=()
    status=0
    for script in "$DEVENV_ROOT"/scripts/lint/*.sh; do
      bash "$script" &
      pids+=("$!")
    done
    for pid in "''${pids[@]}"; do
      wait "$pid" || status=$?
    done
    exit "$status"
  '';

  enterTest = ''
    rustc --version
    cargo nextest --version
    sccache --version
    rust-analyzer --version
    narrac --version
    test -d "$NARRA_SRC/testdata"
    cargo test --workspace --locked
    lint
  '';
}
