#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
rtl=build/rv32/rtl
verilator --binary --timing --assert -j 8 --top HumaCsrTest -Wno-PINMISSING \
  --Mdir build/huma-csr-test -Iverification/rtl \
  "$rtl"/common/{ttg_cfg_pkg,ttg_first_set,ttg_onehot_mux}.sv \
  "$rtl"/backend/csr/{csr_pkg,csr_irq,csr_read,csr_cause_sel,csr_trap_class,csr_trap_target,csr_trap,csr_wbuf,csr_regfile,csr}.sv \
  verification/tests/HumaCsrTest.sv
build/huma-csr-test/VHumaCsrTest
