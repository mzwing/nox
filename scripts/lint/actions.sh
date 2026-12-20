#!/usr/bin/env bash
#
# Checks GitHub Actions workflows

set -euo pipefail

main() {
  cd "${DEVENV_ROOT}"
  actionlint .github/workflows/*.yml
}

main "$@"
