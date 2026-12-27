#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
rtl=${HUMA_RV32_ROOT:-build/rv32}/rtl
mkdir -p build
verilator --binary --timing --assert --top-module huma_walk_tb -j "${JOBS:-4}" \
  --Mdir build/huma_walk_test -Iverification/rtl \
  "$rtl"/common/{ttg_cfg_pkg,ttg_onehot_mux,ttg_first_set}.sv \
  "$rtl"/memsys/memcpu_pkg/memcpu_pkg.sv "$rtl"/memsys/ptw_walk/*.sv \
  "$rtl"/backend/tlb_mmu/tlb_mmu_pkg.sv \
  "$rtl"/backend/tlb_mmu/tlb_mmu_{core,early,lane,lookup,store}.sv \
  "$rtl"/frontend/icache/{icache_pkg,icache_itlb}.sv verification/tests/huma_walk_tb.sv
build/huma_walk_test/Vhuma_walk_tb
