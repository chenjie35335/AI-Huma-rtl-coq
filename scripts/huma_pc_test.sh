#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
rtl=build/rv32/rtl
verilator --binary --timing --assert -j "${JOBS:-12}" --top huma_pc_tb \
  -DHUMA_PC_CONTINUITY -DTTG_EBREAK_TRAP -Wno-PINMISSING -Wno-WIDTHEXPAND -Iverification/rtl \
  --Mdir build/huma-pc-test "$rtl"/common/{ttg_cfg_pkg,ttg_first_set,ttg_onehot_mux}.sv \
  "$rtl"/backend/{dispatch/dis_pkg,rob/pkg/rob_pkg,back_top/back_top_glue}.sv \
  "$rtl"/backend/exu_fu/{exu_fu_pkg,exu_fu_sc_ctl,bru}.sv \
  "$rtl"/backend/rob/{rob_entry,rob_wb_decode,rob_trap_ctrl,rob_core_cpt}.sv \
  verification/tests/huma_pc_tb.sv
build/huma-pc-test/Vhuma_pc_tb
