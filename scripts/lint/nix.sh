#!/usr/bin/env bash
#
# Checks Nix formatting and lints

set -euo pipefail

main() {
  cd "${DEVENV_ROOT}"
  local -a nix_files
  mapfile -t nix_files < <(find . -name '*.nix' -not -path './.devenv*' -not -path './target/*')
  alejandra --check "${nix_files[@]}"
  statix check
  deadnix --fail "${nix_files[@]}"
}

main "$@"
