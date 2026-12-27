#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
rtl=build/rv32/rtl
verilator --binary --timing --assert -j "${JOBS:-12}" --top huma_div_tb \
  -DSYNTHESIS -Wno-UNOPTFLAT -Wno-PINMISSING -Wno-WIDTHEXPAND --Mdir build/huma-div-test \
  "$rtl/common/ttg_cfg_pkg.sv" "$rtl"/backend/exu_fu/{exu_fu_pkg,exu_iter_ctl,div_step,div_core,div_unit}.sv \
  verification/reference/CheckerWithAction.sv verification/tests/huma_div_tb.sv
build/huma-div-test/Vhuma_div_tb +verilator+rand+reset+0
