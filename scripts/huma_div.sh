#!/usr/bin/env bash
# Specialize only the package constant in the div_step combinational unit.
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONPATH="$PWD/build/huma_deps${PYTHONPATH:+:$PYTHONPATH}"
rtl=build/rv32/rtl
out=verification/dut/Divider
mkdir -p build/div "$out"
grep -Eq '^  localparam int XLEN_BITS = 32;' "$rtl/common/ttg_cfg_pkg.sv"
grep -Eq '^  localparam int DIV_MAX_LATENCY = 16;' "$rtl/common/ttg_cfg_pkg.sv"
sed -e 's/import ttg_cfg_pkg::\*; //' -e 's/XLEN_BITS/32/g' \
  "$rtl/backend/exu_fu/div_step.sv" > build/div/div_step.sv
"${PYTHON:-python3.11}" "${VERILROCQ_LAB:-../verilrocq-lab}/generation/generate.py" \
  --input build/div/div_step.sv --top div_step --out build/div --emit-rocq
for name in CircuitNotation Circuit Verification; do
  sed 's/^Require Export /From HumaDut.Divider Require Export /' \
    "build/div/rocq/$name.v" > "$out/$name.v"
done
