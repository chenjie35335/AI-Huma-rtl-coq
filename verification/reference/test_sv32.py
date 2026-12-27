#!/usr/bin/env python3
"""Directed tests on the elaborated RiscvTrans inside CheckerWithAction.sv."""
from pathlib import Path
import re
from subprocess import run
from tempfile import TemporaryDirectory

SV = Path(__file__).with_name("CheckerWithAction.sv")
PC, VA = 0x40803014, 0x80C04000
LW, SW = 0x0000A183, 0x0020A023  # lw x3,0(x1) / sw x2,0(x1)
WRITE_SATP = 0x18009073  # csrrw x0,satp,x1
SUM, MXR, MPRV = 1 << 18, 1 << 19, 1 << 17
X, R, W, U, A, D = 8, 2, 4, 16, 64, 128
FETCH, DATA = 0x503014, 0x604000
VALUE = 0xDEADBEEF


def pte(pa, flags=0):
    return ((pa >> 12) << 10) | flags | 1


def cases():
    # Every step is independent. PTE inputs are observed memory words, not
    # pre-computed translation results. Query addresses are checked too.
    yield "enable Sv32", dict(inst=WRITE_SATP, satp=0, mode=3, rs1=0x90000100), dict(iwalk=0, dwalk=0, fetch=PC)
    yield "S 4KiB", {}, {}
    yield "bare", dict(satp=0), dict(iwalk=0, dwalk=0, fetch=PC, data=VA)
    yield "M bypass", dict(mode=3), dict(iwalk=0, dwalk=0, fetch=PC, data=VA)
    yield "MPRV S", dict(mode=3, status=MPRV | (1 << 11)), dict(iwalk=0, fetch=PC)
    yield "MPRV U denied", dict(mode=3, status=MPRV), dict(iwalk=0, fetch=PC, trap=13)
    yield "S 4MiB", dict(i1=pte(0x400000, A | X), d1=pte(0x800000, A | R)), dict(
        iwalk=1, dwalk=1, fetch=0x403014, data=0x804000)
    yield "unaligned superpage", dict(d1=pte(0x801000, A | R)), dict(dwalk=1, trap=13)
    yield "nonleaf U", dict(d1=pte(0x202000, U)), dict(dwalk=1, trap=13)
    yield "nonleaf A", dict(i1=pte(0x201000, A)), dict(iwalk=1, trap=12)
    yield "nonleaf D", dict(i1=pte(0x201000, D)), dict(iwalk=1, trap=12)
    yield "L0 pointer", dict(d0=pte(0x203000)), dict(trap=13)
    yield "high PPN", dict(d0=pte(1 << 32, A | R)), dict(trap=13)
    yield "U allowed", dict(mode=0, i0=pte(FETCH, A | X | U), d0=pte(DATA, A | R | U)), {}
    yield "U denied", dict(mode=0), dict(trap=12)
    yield "S cannot execute U", dict(i0=pte(FETCH, A | X | U), status=SUM), dict(trap=12)
    yield "SUM off", dict(d0=pte(DATA, A | R | U)), dict(trap=13)
    yield "SUM on", dict(d0=pte(DATA, A | R | U), status=SUM), {}
    yield "MXR off", dict(d0=pte(DATA, A | X)), dict(trap=13)
    yield "MXR on", dict(d0=pte(DATA, A | X), status=MXR), {}
    yield "W without R", dict(inst=SW, d0=pte(DATA, A | W | D)), dict(trap=15)
    yield "clean store", dict(inst=SW, d0=pte(DATA, A | W | R)), dict(trap=15)
    yield "dirty store", dict(inst=SW), {}
    yield "readonly store", dict(inst=SW, d0=pte(DATA, A | R | D)), dict(trap=15)
    yield "load A clear", dict(d0=pte(DATA, R)), dict(trap=13)
    yield "fetch A clear", dict(i0=pte(FETCH, X)), dict(trap=12)
    yield "fetch X clear", dict(i0=pte(FETCH, A | R)), dict(trap=12)
    yield "invalid fetch", dict(i1=0), dict(iwalk=1, trap=12)
    yield "external fetch fault", dict(fault=1), dict(trap=1)
    yield "MEI before fetch", dict(i1=0, irq=0x880, mie=0x880), dict(iwalk=0, trap=0x8000000B)
    yield "masked interrupt", dict(irq=0x800), {}
    yield "delegated load page fault", dict(d0=0, medeleg=1 << 13), dict(trap=13, delegated=True)
    yield "delegated external IRQ", dict(mode=0, mie=0x200, irq=0x200, mideleg=0x200), dict(
        iwalk=0, trap=0x80000009, delegated=True)


def vector(inputs, expected):
    x = dict(satp=0x80000100, mode=1, inst=LW, status=0, irq=0, mie=0, fault=0,
             medeleg=0, mideleg=0, i1=pte(0x201000), d1=pte(0x202000),
             i0=pte(FETCH, A | X), d0=pte(DATA, A | R | W | D)) | inputs
    assign = dict(valid=1, irqLines=x["irq"], now_pc=PC, now_reg_1=x.get("rs1", VA), now_reg_2=VALUE,
                  fetch_0_data=x["inst"] & 0xFFFF, fetch_1_data=x["inst"] >> 16,
                  fetch_0_fault=x["fault"], now_privilege_mode=x["mode"], mem_read_data=VALUE,
                  now_privilege_csr_misa=0x40141100, now_privilege_csr_mtvec=0x101,
                  now_privilege_csr_stvec=0x201, now_privilege_csr_mstatus=x["status"])
    for csr in ("mie", "satp", "medeleg", "mideleg"):
        assign["now_privilege_csr_" + csr] = x[csr]
    trap = expected.get("trap", 0)
    irq = trap & 0xFF if trap >> 31 else 0
    fetch_ok = trap != 12 and not irq
    dwalk = 0 if not fetch_ok or trap == 1 else expected.get("dwalk", 2)
    iwalk = expected.get("iwalk", 2)
    want = dict(commit_exception=int(bool(trap)), event_intrNO=irq, fetchValid=int(fetch_ok),
                mem_read_valid=int(not trap and x["inst"] == LW),
                mem_write_valid=int(not trap and x["inst"] == SW))
    for slot, name, valid, addr in [(1, "d1", dwalk >= 1, 0x10080C), (2, "d0", dwalk == 2, 0x202010),
                                    (4, "i1", iwalk >= 1, 0x100408), (5, "i0", iwalk == 2, 0x20100C)]:
        key = f"tlb_Anotherread_{slot}_"
        assign[key + "data"] = x[name]
        want[key + "valid"] = int(valid)
        if valid:
            want[key + "addr"] = addr
    if fetch_ok:
        want["iFetchpc"] = expected.get("fetch", FETCH)
    if trap:
        delegated = expected.get("delegated", False)
        want["next_privilege_mode"] = 1 if delegated else 3
        want["next_pc"] = (0x200 if delegated else 0x100) + 4 * irq
        prefix = "next_privilege_csr_" + ("s" if delegated else "m")
        want[prefix + "cause"] = trap
        want[prefix + "epc"] = PC
        want[prefix + "tval"] = 0 if irq else PC if trap in (1, 12) else VA
    else:
        want["next_pc"] = PC + 4
        if x["inst"] == WRITE_SATP:
            want["next_privilege_csr_satp"] = x["rs1"]
            return assign, want
        prefix = "mem_read_" if x["inst"] == LW else "mem_write_"
        want[prefix + "addr"] = expected.get("data", DATA)
        want[prefix + "memWidth"] = 32
        if x["inst"] == LW:
            want.update(commit_rdAddr=3, commit_rdData=VALUE)
        else:
            want["mem_write_data"] = VALUE
    return assign, want


def main():
    header = SV.read_text().split("module RiscvTrans(", 1)[1].split(");", 1)[0]
    ports = {name: width for width, name in re.findall(
        r"^\s*input\s+(\[\d+:0\])?\s*io_(\w+)", header, re.M)}
    if len(ports) != header.count("input "):
        raise ValueError("Unrecognized RiscvTrans input declaration")
    lines = ["module bench;"]
    lines.extend(f"reg {width} {p};" for p, width in ports.items())
    lines.append("RiscvTrans dut(" + ",\n".join(f".io_{p}({p})" for p in ports) + ");")
    lines.append("initial begin")
    lines.extend(f"{p} = '0;" for p in ports)
    for i, (name, inputs, expected) in enumerate(cases(), 1):
        assign, want = vector(inputs, expected)
        assert assign.keys() <= ports.keys(), assign.keys() - ports.keys()
        lines.extend(f"{p} = 32'h{val:x};" for p, val in assign.items())
        lines.append("#1;")
        for signal, val in want.items():
            lines.append(f"if (dut.io_{signal} !== 32'h{val:x}) "
                         f'$fatal(1, "{name} {signal}: expected {val:x}, got %h", dut.io_{signal});')
    lines.append(f'$display("PASS {i} RiscvTrans Sv32 cases"); $finish; end endmodule')
    with TemporaryDirectory() as work:
        tb = Path(work) / "tb.sv"
        tb.write_text("\n".join(lines))
        run(["iverilog", "-g2012", "-DSYNTHESIS", "-s", "bench", "-o", "bench", SV.resolve(), tb],
            cwd=work, check=True)
        run(["vvp", "bench"], cwd=work, check=True)


if __name__ == "__main__":
    main()
