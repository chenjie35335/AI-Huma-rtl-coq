#!/usr/bin/env bash
# Rebuild and check the Sv32 leaf classifier, including the SAT miter.
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/huma_rocq9.sh
if [[ ${1:-} != --proof-only ]]; then
  scripts/huma_rv32.sh
  export PYTHONPATH="$PWD/build/huma_deps${PYTHONPATH:+:$PYTHONPATH}"
  "${PYTHON:-python3.11}" scripts/huma_ptw.py
fi
exec scripts/huma_prove.sh --ptw validate
