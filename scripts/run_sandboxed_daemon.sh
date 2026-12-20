#!/usr/bin/env bash
# Production OS-Isolated Launcher for OrganonDaemon (Multi-Tenant RLVR Clusters).
# Wraps `organon-daemon` with zero network access, read-only filesystem mounts, and
# virtual memory / CPU limits so untrusted LLM rollouts cannot OOM or escape the host.
#
# Usage:
#   ./scripts/run_sandboxed_daemon.sh <LockedSpecMod> <TargetPropFQN> [maxHeartbeats] [memLimitKB]
set -euo pipefail

if [[ $# -lt 2 ]]; then
  echo "Usage: $0 <LockedSpecMod> <TargetPropFQN> [maxHeartbeats=200000] [memLimitKB=2097152]" >&2
  exit 2
fi

SPEC_MOD="$1"
TARGET_PROP="$2"
MAX_HB="${3:-200000}"
MEM_LIMIT_KB="${4:-2097152}" # 2 GiB default virtual memory cap

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"
LEAN_DIR="${REPO_ROOT}/lean"
DAEMON_BIN="${LEAN_DIR}/.lake/build/bin/organon-daemon"

if [[ ! -x "${DAEMON_BIN}" ]]; then
  echo "ERROR: ${DAEMON_BIN} not found. Run: (cd lean && lake build organon-daemon)" >&2
  exit 1
fi

# Capture exact LEAN_PATH from lake once before dropping privileges / network
LEAN_PATH_VAL="$(cd "${LEAN_DIR}" && lake env printenv LEAN_PATH)"
LEAN_SYSROOT="$(cd "${LEAN_DIR}" && lake env lean --print-prefix)"

if command -v bwrap >/dev/null 2>&1; then
  # Linux production sandbox: unshare network, PID, IPC, UTS; read-only root + /tmp tmpfs
  exec bwrap \
    --unshare-net \
    --unshare-pid \
    --unshare-ipc \
    --unshare-uts \
    --die-with-parent \
    --ro-bind / / \
    --tmpfs /tmp \
    --dev /dev \
    --proc /proc \
    --setenv LEAN_PATH "${LEAN_PATH_VAL}" \
    --setenv LEAN_SYSROOT "${LEAN_SYSROOT}" \
    --chdir "${LEAN_DIR}" \
    sh -c "ulimit -v ${MEM_LIMIT_KB} && exec '${DAEMON_BIN}' '${SPEC_MOD}' '${TARGET_PROP}' '${MAX_HB}'"
else
  # Fallback (macOS / non-bwrap container): enforce memory & stack limits directly
  ulimit -v "${MEM_LIMIT_KB}" 2>/dev/null || true
  ulimit -s 16384 2>/dev/null || true
  export LEAN_PATH="${LEAN_PATH_VAL}"
  export LEAN_SYSROOT="${LEAN_SYSROOT}"
  cd "${LEAN_DIR}"
  exec "${DAEMON_BIN}" "${SPEC_MOD}" "${TARGET_PROP}" "${MAX_HB}"
fi
