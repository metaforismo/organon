#!/usr/bin/env bash
# Cross-platform Lean 4 TCB + Audit + Daemon builder.
# On macOS 26 (Darwin 25+), uses Apple's system clang/ld with Lean's libdir so
# executables satisfy dyld's strict __DATA_CONST SG_READ_ONLY requirement.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"

cd "${REPO_ROOT}/lean"
if [[ "$(uname -s)" == "Darwin" ]]; then
  LEAN_PREFIX="$(lake env lean --print-prefix)"
  LIBRARY_PATH="${LEAN_PREFIX}/lib${LIBRARY_PATH:+:${LIBRARY_PATH}}" \
    LEAN_CC=/usr/bin/clang \
    lake build OrganonKernel OrganonDemos organon-audit-bin organon-daemon
else
  lake build OrganonKernel OrganonDemos organon-audit-bin organon-daemon
fi

cd "${REPO_ROOT}/lean-bridge"
lake build OrganonBridge
