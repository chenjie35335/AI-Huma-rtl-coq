#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
rtl=build/rv32/rtl
verilator --binary --timing --assert -j 4 --top HumaCsrResidual -Wno-PINMISSING \
  --Mdir build/huma-csr-residual \
  "$rtl"/common/{ttg_cfg_pkg,fp_pkg,ttg_first_set,ttg_onehot_mux}.sv \
  "$rtl"/backend/rob/{pkg/rob_pkg,rob_commit_ctrl,rob_trap_ctrl}.sv \
  "$rtl"/backend/exu_ctrl/{exu_ctrl_pkg,exu_ctrl_csr_req}.sv \
  "$rtl"/backend/csr/{csr_pkg,csr_irq,csr_read,csr_cause_sel,csr_trap_class,csr_trap_target,csr_trap,csr_wbuf,csr_regfile,csr}.sv \
  verification/tests/HumaCsrResidual.sv
build/huma-csr-residual/VHumaCsrResidual
