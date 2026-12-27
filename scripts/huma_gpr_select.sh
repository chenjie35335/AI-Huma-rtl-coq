#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONPATH="$PWD/build/huma_deps${PYTHONPATH:+:$PYTHONPATH}"
"${PYTHON:-python3.11}" "${VERILROCQ_LAB:-../verilrocq-lab}/generation/generate.py" \
  --input build/rv32/rtl/common/ttg_first_set.sv --top ttg_first_set --out build/gpr_select --emit-rocq
mkdir -p verification/gpr
for f in CircuitNotation Circuit Verification; do
  sed 's/^Require Export /From HumaGprSelect Require Export /' \
      "build/gpr_select/rocq/$f.v" > "verification/gpr/$f.v"
done
