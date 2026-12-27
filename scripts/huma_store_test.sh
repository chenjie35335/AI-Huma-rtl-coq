#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
rtl=${HUMA_RV32_ROOT:-build/rv32}/rtl
lsu=$rtl/backend/lsu
mkdir -p build
# The test isolates lp_core. The unused peripheral outputs and unrelated
# inputs are unconnected. All active store inputs are driven.
verilator --binary --timing --assert --top-module huma_store_tb -j "${JOBS:-12}" \
  -Wno-SYMRSVDWORD -Wno-UNOPTFLAT -Wno-PINMISSING -Wno-WIDTHEXPAND --unroll-count 256 \
  --Mdir build/store_test -Iverification/rtl \
  "$rtl"/common/{ttg_cfg_pkg,ttg_first_set,ttg_onehot_to_idx,ttg_popcount}.sv \
  "$rtl"/backend/dispatch/dis_pkg.sv "$lsu"/{lsu_pkg,lp_pkg,lsu_lrsc}.sv \
  "$lsu"/lp_[a-oq-z]*.sv "$lsu"/lp_p{ickn,tr}.sv verification/reference/CheckerWithAction.sv verification/tests/huma_store_tb.sv
build/store_test/Vhuma_store_tb
