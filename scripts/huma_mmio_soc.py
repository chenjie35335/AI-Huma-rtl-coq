"""Check MMIO requests and matching retirement on the joined RV32 SoC."""
from pathlib import Path
import re
import subprocess

out = Path("build/huma-mmio-soc")
checker = Path("verification/reference/CheckerWithAction.sv")
assertions = [n for n, line in enumerate(checker.read_text().splitlines(), 1)
              if re.match(r"^      assert\(", line)]
if len(assertions) != 71:
    raise SystemExit(f"unexpected checker assertion count {len(assertions)}")

# Test both ends of each signed canonical range and both unsigned boundaries.
cases = [
    ("lb", 0, 8, [0x7f, 0x80, 0xffffff7f, 0xffffff80]),
    ("lh", 1, 16, [0x7fff, 0x8000, 0xffff7fff, 0xffff8000]),
    ("lw", 2, 32, [0x89abcdef]),
    ("lbu", 4, 8, [0xff, 0x100]),
    ("lhu", 5, 16, [0xffff, 0x10000]),
    ("lb_x0", 0, 8, [0x80]),
]
for name, f3, width, values in cases:
    rd = 0 if name == "lb_x0" else 2
    insn = (1 << 15) | (f3 << 12) | (rd << 7) | 3
    for value in values:
        label = f"{name}_{value:08x}"
        run = subprocess.run(
            [str(out / "obj/VHumaMmioSoc"), "+verilator+error+limit+100",
             f"+load={insn:08x}", f"+value={value:08x}"],
            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=45)
        log = run.stdout
        (out / f"{label}.log").write_text(log)
        requests = re.findall(r"^request cycle=(\d+) (.*)$", log, re.M)
        commits = re.findall(r"^commit cycle=(\d+) (.*)$", log, re.M)
        failures = re.findall(r"%Error: .*?CheckerWithAction\.sv:(\d+):", log)
        actual = [assertions.index(int(line)) for line in failures]
        ext = value & ((1 << width) - 1)
        if f3 < 4 and ext & (1 << (width - 1)):
            ext = (ext - (1 << width)) & 0xffffffff
        expected = [69, 70] if rd and ext != value else []
        req = f"addr=10000000 f3={f3} data={value:08x}"
        commit = (f"pc=00000004 insn={insn:08x} excp=0 irq=0 mem=1 addr=10000000 "
                  f"width={width} raw={value:08x} wen={int(rd != 0)} rd={rd} "
                  f"dut={value if rd else 0:08x} ref={ext if rd else 0:08x}")
        if (run.returncode or actual != expected or log.count("%Error:") != len(expected)
                or len(requests) != 1 or requests[0][1] != req
                or len(commits) != 2 or commits[1][1] != commit
                or not commits[0][1].startswith("pc=00000000 insn=100000b7 excp=0 irq=0 ")
                or int(requests[0][0]) >= int(commits[1][0])):
            raise SystemExit(f"{label}: expected failures {expected}, found {actual}\n{log}")
        print(label, "request", requests[0][0], "retirement", commits[1][0], "failed", actual)
