#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
rtl=${HUMA_RV32_ROOT:-build/rv32}/rtl
mkdir -p build
verilator --binary --timing --assert --top-module huma_gpr_tb -j "${JOBS:-4}" \
  --Mdir build/gpr_test -Iverification/rtl \
  "$rtl"/common/{ttg_cfg_pkg,ttg_onehot_mux,ttg_first_set,ttg_popcount}.sv \
  "$rtl"/backend/ren/{ren_pkg,ren_commit_filter,ren_last_write,ren_rat}.sv \
  "$rtl"/backend/prf/prf_regfile.sv verification/tests/huma_gpr_tb.sv
build/gpr_test/Vhuma_gpr_tb
