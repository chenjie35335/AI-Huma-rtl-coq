#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
ulimit -c 0
bash scripts/huma_rv32.sh
python3 scripts/huma_join.py
out=build/huma-return-soc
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
    -MAKEFLAGS 'OPT_FAST=-O0' --Mdir ../huma-return-soc/obj --top-module HumaReturnSoc \
    rtl/common/{ttg_cfg_pkg,fp_pkg}.sv rtl/frontend/bpu/bpu_pkg.sv "${sources[@]}" \
    ../huma-return-soc/idu_ctrl_decode.sv ../huma_join/{core_top,soc_top,dcache}.sv \
    ../../verification/reference/CheckerWithAction.sv ../../verification/tests/HumaReturnSoc.sv
) >"$out/build.log" 2>&1 || { tail -30 "$out/build.log"; exit 1; }
# Keep simulating after a failed assertion to collect both MSTATUS comparators
# and to distinguish earlier EPC-write failures from a later xRET failure.
python3 - "$out" <<'PY'
from pathlib import Path
import re, subprocess, sys
out = Path(sys.argv[1])
checker = Path("verification/reference/CheckerWithAction.sv")
lines = [n for n, line in enumerate(checker.read_text().splitlines(), 1)
         if re.match(r"^      assert\(", line)]
if len(lines) != 71:
    raise SystemExit(f"unexpected checker assertion count {len(lines)}")
cases = [
    ("control", ["14125073", "10200073"], [], False),
    ("sepc", ["14115073", "10200073"], [24], False),
    ("mepc", ["34115073", "30200073"], [39, 24], False),
    ("mepc_selected", ["34115073", "30200073"], [24], True),
    ("sepc_odd", ["1410d073", "10200073"], [47, 24], False),
    ("sepc_odd_selected", ["1410d073", "10200073"], [24], True),
    ("mepc_odd", ["3410d073", "30200073"], [39, 24], False),
    ("mepc_odd_selected", ["3410d073", "30200073"], [24], True),
    ("mprv_mret", ["000200b7", "30009073", "30200073"], [33, 49], False),
    ("mprv_sret", ["000200b7", "30009073", "10200073"], [33, 49], False),
]
for name, words, expected, slot1 in cases:
    args = [str(out / "obj/VHumaReturnSoc"), "+verilator+error+limit+100"]
    args += [f"+{k}={w}" for k, w in zip(("first", "second", "third"), words)]
    if slot1:
        args.append("+slot1_prefix")
    run = subprocess.run(args, text=True, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, timeout=45)
    log = run.stdout
    (out / (name + ".log")).write_text(log)
    failures = re.findall(r"%Error: .*?CheckerWithAction\.sv:(\d+):", log)
    actual = [lines.index(int(line)) for line in failures]
    retired = re.findall(r"pc=\w+ x=(\w+) excp=0 irq=0", log)
    print(name, "retired", retired, "failed", actual)
    if (run.returncode or retired != words[int(slot1):] or actual != expected
            or log.count("%Error:") != len(expected)):
        raise SystemExit(log)
PY
python3 scripts/huma_line_soc.py
python3 scripts/huma_branch_soc.py
