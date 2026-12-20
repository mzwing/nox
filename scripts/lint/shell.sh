#!/usr/bin/env bash
#
# Checks the shell scripts against Google Shell Style

set -euo pipefail

main() {
  cd "${DEVENV_ROOT}"
  local -a scripts
  mapfile -t scripts < <(find scripts -name '*.sh')
  shellcheck "${scripts[@]}"
  shfmt -i 2 -ci -bn -d "${scripts[@]}"
}

main "$@"
