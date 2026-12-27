"""Check page-fault mismatches for reserved RV32 access widths and LR.W."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess
import sys

root = Path(sys.argv[1] if len(sys.argv) > 1 else "build/huma-root-soc")
src = Path("verification/reference/CheckerWithAction.sv").read_text().splitlines()
ports = [n for n, line in enumerate(src, 1) if line.startswith("      assert(")]
assert len(ports) == 71
for p, csr in ((40, "mcause"), (41, "mtval")):
    assert "io_nextPrivilege_csr_" + csr + " ==" in src[ports[p] - 1]


def run(case):
    inst, expected = case
    store = (inst & 127) == 35
    # satp.Sv32 root PPN=1, mstatus.MPRV=1, MPP=S, MXR=0.
    code = [0x800001B7, 0x00118193, 0x18019073, 0x000210B7,
            0x80008093, 0x30009073, inst, 0x6F]
    args = [str(root / "obj/VRootSoc"), "+verilator+error+limit+500",
            "+pte=c3" if store else "+pte=c9"]
    args.extend(f"+i{i}={v:08x}" for i, v in enumerate(code))
    log = subprocess.run(args, capture_output=True, text=True, timeout=90,
                         check=True).stdout
    (root / f"faultwidth_{inst:08x}.log").write_text(log)
    ticks = re.findall(fr"cycle=(\d+) pc=00000018 insn={inst:08x} excp=1 irq=0 satp=80000001 mode=3", log)
    errors = [(int(t), ports.index(int(n))) for t, n in
              re.findall(r"\[(\d+)\] %Error: CheckerWithAction.sv:(\d+):", log)]
    assert ticks and log.count("%Error:") == len(errors), hex(inst)
    want = [(10 * int(tick) + 5, p) for tick in ticks for p in expected]
    assert errors == want, (hex(inst), errors, want)
    return f"{inst:08x}", len(ticks), errors


if __name__ == "__main__":
    cases = [(0x10000503 | f << 12, [40, 41] if f in (3, 6, 7) else [])
             for f in range(8)]
    cases.extend((0x10300023 | f << 12, [40, 41] if f >= 3 else [])
                 for f in range(8))
    cases.extend((v, [40]) for v in (0x10101503, 0x10105503, 0x103010A3))
    cases.extend((0x10002503 | offset << 20, [40]) for offset in (1, 2, 3))
    cases.extend((0x10302023 | offset << 7, [40]) for offset in (1, 2, 3))
    cases.append((0x1000252F, [40]))
    with ThreadPoolExecutor(4) as pool:
        for row in pool.map(run, cases):
            print(*row, flush=True)
