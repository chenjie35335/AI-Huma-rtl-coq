#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
bash scripts/huma_rv32.sh
ulimit -c 0
rtl=${HUMA_RV32_ROOT:-build/rv32}/rtl
m=$rtl/memsys
out=build/wb_hold_test
mapfile -t axi < <(find "$m"/axi* -name '*.sv' ! -name '*_pkg.sv' | sort)
verilator --binary --timing --assert --top-module huma_wb_hold_tb -j "${JOBS:-12}" --x-initial 0 \
 -Wno-SYMRSVDWORD -Wno-UNOPTFLAT -Wno-PINMISSING -Wno-WIDTHEXPAND --unroll-count 256 \
 --Mdir "$out" "$rtl"/common/{ttg_cfg_pkg,ttg_first_set,ttg_onehot_to_idx,ttg_popcount,ttg_onehot_mux}.sv \
 "$m"/dcache/{dcache_pkg,dcache_wb_find,dcache_wb}.sv "$m"/memcpu_pkg/*.sv \
 "$m"/axi_interconnect/axi_ic_pkg.sv "$m"/axi_llc/axi_llc_pkg.sv \
 "${axi[@]}" "$m"/mem_top/mem_axi.sv verification/tests/huma_wb_hold_tb.sv
"$out"/Vhuma_wb_hold_tb
