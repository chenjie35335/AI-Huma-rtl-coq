#!/usr/bin/env python3
"""Generate mul_core after substituting the RV32 package constant."""
import os
from pathlib import Path
from subprocess import run
import sys

os.chdir(Path(__file__).resolve().parents[1])
rtl = Path('build/rv32/rtl')
work = Path('build/mul')
work.mkdir(parents=True, exist_ok=True)
assert 'localparam int XLEN_BITS = 32;' in (rtl / 'common/ttg_cfg_pkg.sv').read_text()
sv = (rtl / 'backend/exu_fu/mul_core.sv').read_text()
sv = sv.replace(' import ttg_cfg_pkg::*;', '').replace('XLEN_BITS', '32')
source = work / 'mul_core.sv'
source.write_text(sv)
lab = Path(os.environ.get('VERILROCQ_LAB', '../verilrocq-lab'))
run([sys.executable, lab / 'generation/generate.py', '--input', source, '--top', 'mul_core',
     '--out', work / 'native', '--emit-rocq'], check=True)
rocq = work / 'native/rocq'
# Inline local notations so compilation does not require a Load search path.
for name in ('mul_core_Circuit.v', 'mul_core_Verification.v'):
    result = (rocq / name).read_text().replace('Load "mul_core_Notation".',
                                              (rocq / 'mul_core_Notation.v').read_text())
    (Path('verification/checker') / name).write_text(result)
