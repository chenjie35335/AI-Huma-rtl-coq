#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
rtl=${HUMA_RV32_ROOT:-build/rv32}/rtl
verilator --binary --timing --assert --top-module huma_fetch_tb -j "${JOBS:-4}" \
  --Mdir build/fetch_test -Iverification/rtl -DHUMA_WALK -Wno-SELRANGE \
  "$rtl"/common/{ttg_cfg_pkg,ttg_onehot_mux,ttg_first_set}.sv \
  "$rtl"/backend/tlb_mmu/tlb_mmu_{pkg,early,lane,lookup,store,core}.sv \
  "$rtl"/frontend/icache/icache_{pkg,itlb,resp}.sv "$rtl"/frontend/front_fifo.sv \
  verification/tests/huma_fetch_tb.sv
build/fetch_test/Vhuma_fetch_tb
