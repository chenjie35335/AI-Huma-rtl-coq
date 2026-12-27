"""Check the odd-PC branch edge and report any earlier CSR and return failures."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess
import sys

root = Path(sys.argv[1])
source = Path("verification/reference/CheckerWithAction.sv").read_text().splitlines()
ports = [i for i, line in enumerate(source, 1) if line.startswith("      assert(")]
assert len(ports) == 71


def check(case):
    c, name, word, offset = case
    name = f"branch_odd_c{c}_{name}"
    pc = 9 + 4*c
    head = [0x30126073] if c else []  # CSRRSI misa,4
    # Program memory is word-addressed. Return to byte 1 of the third or fourth word.
    program = head + [0x34105073 | (pc << 15), 0x30200073,
                      ((word << 8) & 0xffffffff) | 0x13, word >> 24]
    args = [f"+i{i}={v:08x}" for i, v in enumerate(program)]
    log = subprocess.run([str(root / "obj/VIdleSoc"), "+verilator+error+limit+500", *args],
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                         check=True, timeout=90).stdout
    (root / f"{name}.log").write_text(log)
    edge = re.search(rf"cycle=(\d+) pc={pc:08x} insn={word:08x} excp=0 irq=0 NPC=(\S+)", log)
    assert edge, name
    tick = int(edge[1])*10+5
    errors = [(int(t), ports.index(int(n))) for t, n in
              re.findall(r"\[(\d+)\] %Error: CheckerWithAction.sv:(\d+):", log)
              if int(t) <= tick]
    prior = [(285, 28), (555, 39), (825, 24)] if c else [(285, 39), (555, 24)]
    assert [e for e in errors if e[0] < tick] == prior, (name, errors)
    assert len(errors) == sum(int(t) <= tick for t in re.findall(r"\[(\d+)\] %Error:", log))
    indirect = word & 127 == 103
    target = offset & ~1 if indirect else pc + offset
    bad = (not c and target & 2) if indirect else offset != 4
    ref = 0 if bad else target
    ports_at_edge = [p for t, p in errors if t == tick]
    assert edge[2] == f"{target:08x}/{ref:08x}", (name, edge[2])
    assert ports_at_edge == ([24, 25, 27, 33, 39, 41, 49] if bad else []), (name, ports_at_edge)
    return name, edge.groups(), prior, ports_at_edge


cases = [(c, name, word, off) for c in (0, 1) for name, word, off in (
    ("jal", 0x0080006f, 8), ("beq", 0x00000463, 8), ("bne", 0x00001463, 4),
    ("jalr4", 0x00400067, 4), ("jalr5", 0x00500067, 5),
    ("jalr6", 0x00600067, 6), ("jalr7", 0x00700067, 7))]
with ThreadPoolExecutor(4) as pool:
    for result in pool.map(check, cases):
        print(*result)
