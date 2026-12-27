#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
rtl=${HUMA_RV32_ROOT:-build/rv32}/rtl
verilator --binary --timing --assert -j "${JOBS:-8}" --top HumaIrqTest -Wno-PINMISSING -Wno-WIDTHEXPAND \
  --Mdir build/huma-irq-test \
  "$rtl"/common/{ttg_cfg_pkg,ttg_first_set,ttg_onehot_mux}.sv \
  "$rtl"/backend/csr/{csr_pkg,csr_irq,csr_cause_sel,csr_trap_class,csr_trap_target,csr_trap}.sv \
  verification/reference/CheckerWithAction.sv verification/tests/HumaIrqTest.sv
build/huma-irq-test/VHumaIrqTest
