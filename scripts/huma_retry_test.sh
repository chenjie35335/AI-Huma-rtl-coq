#!/usr/bin/env bash
set -euo pipefail
ulimit -c 0
cd "$(dirname "$0")/.."
bash scripts/huma_rv32.sh
rtl=${HUMA_RV32_ROOT:-build/rv32}/rtl
lsu=$rtl/backend/lsu
dc=$rtl/memsys/dcache
verilator --binary -MAKEFLAGS OPT_FAST=-O0 --timing --assert --top-module huma_retry_tb -j "${JOBS:-24}" \
  -Wno-SYMRSVDWORD -Wno-UNOPTFLAT -Wno-PINMISSING -Wno-WIDTHEXPAND --unroll-count 256 \
  --Mdir build/retry_test_prf "$rtl"/common/{ttg_cfg_pkg,ttg_onehot_mux,ttg_first_set,ttg_onehot_to_idx,ttg_popcount}.sv \
  "$rtl"/backend/prf/{prf_wb_pipe,prf_write_arb,prf_regfile,prf_bypass}.sv \
  "$rtl"/backend/exu_fu/{exu_fu_sc_ctl,agu}.sv \
  "$rtl"/backend/dispatch/dis_pkg.sv "$lsu"/{lsu_pkg,lp_pkg,lsu_lrsc}.sv \
  "$lsu"/lp_[a-oq-z]*.sv "$lsu"/lp_p{ickn,tr}.sv "$dc"/dcache_pkg.sv \
  "$dc"/dcache_[a-oq-z]*.sv "$dc"/dcache_pf.sv "$dc"/dcache.sv verification/tests/huma_retry_tb.sv
build/retry_test_prf/Vhuma_retry_tb
build/retry_test_prf/Vhuma_retry_tb +early
build/retry_test_prf/Vhuma_retry_tb +mmio
build/retry_test_prf/Vhuma_retry_tb +mmio +early
build/retry_test_prf/Vhuma_retry_tb +wrap
build/retry_test_prf/Vhuma_retry_tb +wrap +early
build/retry_test_prf/Vhuma_retry_tb +wrap +mmio
build/retry_test_prf/Vhuma_retry_tb +wrap +mmio +early
for wrap in '' '+wrap'; do
  for first in '' '+mmio'; do
    for timing in '' '+early'; do
      build/retry_test_prf/Vhuma_retry_tb +defer $wrap $first $timing
    done
  done
done
