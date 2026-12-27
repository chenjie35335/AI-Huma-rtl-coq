#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
ulimit -c 0
bash scripts/huma_rv32.sh
python3 scripts/huma_join.py
out=build/huma-root-soc
mkdir -p "$out"
# Verilator 5.028 requires numeric assignment-pattern keys in this IDU ROM.
# Substitute the declared integer constants only in those keys.
python3 - "$out" <<'PY'
from pathlib import Path
import re, sys
src = Path('build/rv32/rtl/backend/idu/idu_ctrl_decode.sv').read_text()
vals = dict(re.findall(r'\b(CLS_\w+)\s*=\s*(\d+)', src))
patched = re.sub(r'(?m)^(\s*)(CLS_\w+):', lambda m: m[1] + vals[m[2]] + ':', src)
Path(sys.argv[1], 'idu_ctrl_decode.sv').write_text(patched)
PY
(
  cd build/rv32
  mapfile -t sources < <(bash scripts/rtl_files.sh | grep -Ev '/(ttg_cfg_pkg|fp_pkg|bpu_pkg|idu_ctrl_decode|soc_top|core_top|dcache)\.sv$')
  verilator --binary --timing --assert -j "${JOBS:-16}" -Wno-fatal -Wno-lint -Wno-style \
    -Wno-UNOPTFLAT -Wno-PINMISSING -DTTG_EBREAK_TRAP -DHUMA_PC_CONTINUITY -DHUMA_WALK \
    -Irtl/common -I../huma_join -I../../verification/rtl --x-initial 0 --x-assign 0 \
    -MAKEFLAGS 'OPT_FAST=-O0' --Mdir ../huma-root-soc/obj --top-module RootSoc \
    rtl/common/{ttg_cfg_pkg,fp_pkg}.sv rtl/frontend/bpu/bpu_pkg.sv "${sources[@]}" \
    ../huma-root-soc/idu_ctrl_decode.sv ../huma_join/{core_top,soc_top,dcache}.sv \
    ../../verification/reference/CheckerWithAction.sv ../../verification/tests/RootSoc.sv
) >"$out/build.log" 2>&1 || { tail -30 "$out/build.log"; exit 1; }
python3 scripts/huma_root_soc.py "$out" | tee "$out/summary.log"
python3 scripts/huma_fetch_pte_soc.py "$out" | tee "$out/pte.log"
python3 scripts/huma_data_pte_soc.py "$out" | tee "$out/data.log"
python3 scripts/huma_data_root_soc.py "$out" | tee "$out/data-root.log"
python3 scripts/huma_fault_root_soc.py "$out" | tee "$out/fault-root.log"
python3 scripts/huma_fault_deleg_soc.py "$out" | tee "$out/fault-deleg.log"
