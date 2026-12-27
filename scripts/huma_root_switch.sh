#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
rtl=build/rv32/rtl
verilator --binary --timing --assert -j 4 --top HumaRootSwitch \
  --Mdir build/huma-root-switch \
  "$rtl"/common/{ttg_cfg_pkg,ttg_first_set,ttg_onehot_mux}.sv \
  "$rtl"/backend/tlb_mmu/tlb_mmu_{pkg,store,lookup,lane,early,core}.sv \
  verification/tests/HumaRootSwitch.sv
build/huma-root-switch/VHumaRootSwitch
