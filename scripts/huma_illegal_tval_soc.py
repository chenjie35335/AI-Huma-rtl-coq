"""Verify TVAL on illegal instructions with and without delegation to S."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess
import sys

root = Path(sys.argv[1] if len(sys.argv) > 1 else "build/huma-irq-soc")
source = Path("verification/reference/CheckerWithAction.sv").read_text().splitlines()
ports = [n for n, line in enumerate(source, 1) if line.startswith("      assert(")]
assert len(ports) == 71


def run(case):
    insn, delegated = case
    # csrwi medeleg,4/0 ; csrwi mepc,12 ; mret ; illegal instruction in U
    name = f"illegal_tval_{'s' if delegated else 'm'}_{insn:08x}"
    rom = [0x30225073 if delegated else 0x30205073, 0x34165073, 0x30200073, insn]
    args = [f"+i{n}={v:08x}" for n, v in enumerate(rom)]
    log = subprocess.run([str(root / "obj/VIdleSoc"), "+verilator+error+limit+200", *args],
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                         timeout=120, check=True).stdout
    (root / (name + ".log")).write_text(log)
    commits = [(int(t), int(pc, 16), int(word, 16), int(exc), int(irq), int(dut, 16), int(ref, 16))
               for t, pc, word, exc, irq, dut, ref in re.findall(
                   r"cycle=(\d+) pc=(\w+) insn=(\w+) excp=(.) irq=(.) NPC=(\w+)/(\w+)", log)
               if int(t) <= 109]
    assert commits == [(28 + 27*i, 4*i, word, int(i == 3), 0, (4*i+4) % 16, (4*i+4) % 16)
                       for i, word in enumerate(rom)], (name, commits)
    lines = [ports.index(int(line)) for time, line in re.findall(
        r"\[(\d+)\] %Error: CheckerWithAction.sv:(\d+):", log) if int(time) == 1095]
    expected = insn if insn & 3 == 3 else insn & 0xffff
    if not delegated:
        expected = 0
    assert lines == ([] if insn == expected else [48 if delegated else 41]), (name, lines)
    assert len(lines) == sum(int(t) <= 1095 for t in re.findall(r"\[(\d+)\] %Error:", log)), name
    print(name, lines)


cases = [(x, d) for d in (False, True) for x in
         (0x399020f3, 0x7b0020f3, 0xffffffff, 0x00010000, 0xdead0001, 0)]
with ThreadPoolExecutor(4) as pool:
    list(pool.map(run, cases))


def missing_csr(address):
    # The reference accepts these reads. This is distinct from a TVAL-only failure.
    insn = (address << 20) | 0x20f3
    name = f"illegal_cause_{address:03x}"
    log = subprocess.run([str(root / "obj/VIdleSoc"), "+verilator+error+limit+200", f"+i0={insn:08x}"],
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                         timeout=120, check=True).stdout
    (root / (name + ".log")).write_text(log)
    assert f"cycle=28 pc=00000000 insn={insn:08x} excp=1 irq=0 NPC=00000000/00000004" in log
    lines = [ports.index(int(line)) for time, line in re.findall(
        r"\[(\d+)\] %Error: CheckerWithAction.sv:(\d+):", log) if int(time) == 285]
    assert lines == [24, 25, 33, 40, 41, 49, 67], (name, lines)
    assert len(lines) == sum(int(t) <= 285 for t in re.findall(r"\[(\d+)\] %Error:", log)), name
    print(name, lines)


with ThreadPoolExecutor(4) as pool:
    list(pool.map(missing_csr, (0x306, 0x3a0, 0xb00, 0xc00, 0xf11, 0xf12)))
