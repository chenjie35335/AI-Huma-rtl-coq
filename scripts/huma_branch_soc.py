"""Check just the branch retirement edge, before any faults fetching its target."""
from pathlib import Path
import re
import subprocess

out = Path("build/huma-return-soc")
src = Path("verification/reference/CheckerWithAction.sv").read_text().splitlines()
ports = {line: i for i, line in enumerate(n for n, s in enumerate(src, 1)
                                         if s.startswith("      assert("))}
assert len(ports) == 71


def check(name, word, target):
    run = subprocess.run([str(out / "obj/VHumaReturnSoc"), "+verilator+error+limit+100",
                          "+line_test", "+first=00100093", f"+second={word:08x}"],
                         text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=20)
    (out / f"branch_{name}.log").write_text(run.stdout)
    event = re.search(rf"cycle=(\d+) pc=00000004 x={word:08x} excp=0 irq=0 .*?NPC=(\w+)/(\w+)", run.stdout)
    if run.returncode or not event:
        raise AssertionError(name)
    tick = int(event[1])*10+5
    failures = [(int(t), ports[int(n)]) for t, n in re.findall(
        r"\[(\d+)\] %Error: CheckerWithAction.sv:(\d+):", run.stdout) if int(t) <= tick]
    print(name, event.groups(), failures)
    if (int(event[2], 16), int(event[3], 16)) != (target, 0 if target % 4 else target):
        raise AssertionError(name)
    expected = [(tick, p) for p in (24, 25, 33, 39, 41, 49)] if target % 4 else []
    if failures != expected:
        raise AssertionError(name)


for off in (6, 8):
    check(f"jal_{off}", (off << 20) | 0x6f, 4 + off)
    for low in (0, 1):
        check(f"jalr_{off}_{low}", ((off+low) << 20) | 0x67, off)
    for f in (0, 1, 4, 5, 6, 7):
        for rs2 in (0, 1):
            take = (rs2 == 0) if f in (0, 5, 7) else (rs2 == 1)
            check(f"b{f}_{off}_{rs2}", (rs2 << 20) | (f << 12) | (off << 7) | 0x63,
                  4 + off if take else 8)
