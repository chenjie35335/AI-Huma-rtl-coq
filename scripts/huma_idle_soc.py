"""Check CSR buffer and MIP counterexamples using DDR and interrupt inputs."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import re
import subprocess
import sys

out = Path(sys.argv[1])
checker = Path("verification/reference/CheckerWithAction.sv").read_text().splitlines()
indices = [n for n, line in enumerate(checker, 1) if re.match(r"^      assert\(", line)]
if len(indices) != 71:
    raise SystemExit("Unexpected CheckerWithAction assertion count")

# A CSRRWI with immediate 2 is interrupted at execute. The handler starts at
# reset MTVEC (zero) so the very first MIP read is also the handler's read.
cases = {
    0x300: [33, 49], 0x301: [28], 0x302: [42], 0x303: [43], 0x304: [38, 50],
    0x305: [35], 0x340: [34], 0x341: [39], 0x342: [40], 0x343: [41], 0x344: [37, 51],
    0x100: [33, 49], 0x104: [], 0x105: [46], 0x140: [52], 0x141: [47], 0x142: [45],
    0x143: [48], 0x144: [], 0x180: [53], 0xf14: [32],
}
runs = [(f"csr_{a:03x}", a, 2, 107, errors) for a, errors in cases.items()]
runs += [
    ("delegated_sie", 0x104, 2, 134, [38, 50]),
    ("delegated_sip", 0x144, 2, 134, [37, 51]),
    ("minimal", 0x340, 1, 107, [34]),
    ("unchanged", 0x340, 0, 107, []),
    ("masked", 0x344, 1, 107, []),
    ("early", 0x340, 1, 106, []),
    ("late", 0x340, 1, 108, []),
    ("no_irq", 0x340, 1, -1, []),
]


def check(name, args, expected):
    cmd = [str(out / "obj/VIdleSoc"), "+verilator+error+limit+100", *args]
    run = subprocess.run(cmd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=90)
    log = run.stdout
    target = out / f"{name}.log"
    target.write_text(log)
    errors = [indices.index(int(n)) for n in re.findall(r"%Error: .*?CheckerWithAction\.sv:(\d+):", log)]
    if run.returncode or errors != expected or log.count("%Error:") != len(errors):
        raise RuntimeError(f"{name} unexpected failures {errors}, see {target}")
    return log


def simulate(case):
    name, addr, imm, irq, expected = case
    opcode = (addr << 20) | (imm << 15) | 0x5073
    words = [0x344020f3, 0x30409073]
    if irq == 134:
        words.append(0x30315073)  # Delegate SSIP before enabling interrupts.
    words += [0x30045073, opcode]
    args = [f"+irq={irq}"] + [f"+i{i}={word:08x}" for i, word in enumerate(words)]
    log = check(name, args, expected)
    if irq in (107, 134):
        checks = [
            f"cycle={irq} timer=1 re=0 we=1 ex={addr:03x}",
            f"cycle={irq+1} timer=0 re=0 we=0 ex=000 resp=1 commit=0 drop=0 pending=1",
            f"cycle={irq+2} pc={(len(words)-1)*4:08x} insn={opcode:08x} excp=1 irq=1",
            f"cycle={irq+27} timer=0 re=1 we=0 ex=344",
            f"cycle={irq+28} timer=0 re=0 we=0 ex=000 resp=0 commit=1 drop=0 pending=1 fire=1 idx={addr:03x}",
            f"cycle={irq+29} pc=00000000 insn=344020f3 excp=0 irq=0",
        ]
        if name == "minimal":
            checks.append("MSCRATCH=00000001/00000000")
        if not all(phrase in log for phrase in checks):
            raise RuntimeError(f"{name} unexpected timing, see {out / (name + '.log')}")
    return f"{name}: {' '.join(f'{word:08x}' for word in words)} irq={irq} assertions={expected}"


def seip(case):
    # A pure MIP read can see the sample change one cycle before retirement.
    # A pure MSCRATCH read isolates retirement from that sample.
    first, edge, cycle = case
    name = f"seip_{edge}_{cycle}" if first == 0x00100093 else f"seip_{first:08x}_{edge}_{cycle}"
    args = [f"+rise={cycle}"] if edge == "rise" else ["+rise=15", f"+fall={cycle}"]
    args.append(f"+i0={first:08x}")
    expected = [37, 51] if cycle == 27 else []
    if first == 0x344020f3 and cycle == 26:
        expected = [69, 70]
    log = check(name, args, expected)
    after = int((cycle <= 27) == (edge == "rise"))
    before = int((cycle < 27) == (edge == "rise"))
    checks = [
        f"cycle=27 ROB=01 seip={after}",
        f"cycle=28 pc=00000000 insn={first:08x} excp=0 irq=0 NPC=00000004/00000004 "
        f"MIE=00000000 MIP={after << 9:08x}/{before << 9:08x}",
    ]
    if first != 0x00100093:
        checks += [
            f"cycle=26 timer=0 re=1 we=0 ex={first >> 20:03x}",
            "cycle=27 timer=0 re=0 we=0 ex=000 resp=0 commit=1 drop=0 pending=0 fire=0",
        ]
    if not all(phrase in log for phrase in checks) or "we=1" in log or "irq=1" in log:
        raise RuntimeError(f"{name} unexpected execution, see {out / (name + '.log')}")
    return f"{name}: {first:08x} assertions={expected}"


def machine_pin(case):
    pin, first, edge, cycle = case
    name = f"mip{pin}_{first:08x}_{edge}_{cycle}"
    args = [f"+rise={cycle}"] if edge == "rise" else ["+rise=15", f"+fall={cycle}"]
    args += [f"+pin={pin}", f"+i0={first:08x}"]
    reads_mip = first == 0x344020f3
    expected = [69, 70] if reads_mip and cycle == 26 else []
    log = check(name, args, expected)

    def level(t):
        return int((cycle <= t) == (edge == "rise"))

    mask = (1 << pin) if reads_mip else 0
    timer = int(pin == 7)
    checks = [
        f"cycle=26 timer={timer * level(26)} re=1 we=0 ex={first >> 20:03x}",
        f"cycle=27 ROB=01 seip=0 meip={(1 - timer) * level(27)} mtip={timer * level(27)}",
        f"cycle=27 timer={timer * level(27)} re=0 we=0 ex=000 resp=0 commit=1 drop=0 pending=0 fire=0",
        f"cycle=28 pc=00000000 insn={first:08x} excp=0 irq=0 NPC=00000004/00000004 "
        "MIE=00000000 MIP=00000000/00000000",
        f"RD={mask * level(25):08x}/{mask * level(26):08x}",
    ]
    if not all(phrase in log for phrase in checks) or "we=1" in log or "irq=1" in log:
        raise RuntimeError(f"{name} unexpected execution, see {out / (name + '.log')}")
    return f"{name}: {first:08x} assertions={expected}"


def read_cases():
    # Exercise each writable hidden bit separately with ADDI/LUI, CSRW, CSRR.
    masks = {0x300: (0x8001e011, [33, 49]), 0x100: (0x80000011, [33, 49]),
             0x301: (0x3c000000, [28]), 0x305: (2, [35]),
             0x341: (3, [39]), 0x141: (3, [47])}
    for addr, (mask, prior) in masks.items():
        for bit in range(32):
            value = 1 << bit
            if not mask & value:
                continue
            insn = (value | 0xb7) if bit >= 12 else (value << 20 | 0x93)
            words = [insn, addr << 20 | 0x9073, addr << 20 | 0x2173]
            before = [] if (addr, bit) == (0x141, 1) else prior
            yield f"read_{addr:03x}_bit{bit}", words, before, value, 0
    yield "read_sepc_min", [0x14115073, 0x141020f3], [], 2, 0

    # The MISA write already fails #28. Track it separately from the read.
    earlier = {0x341: [39], 0x305: [35], 0xf14: [24, 25, 32, 33, 39, 40, 49]}
    for addr in cases:
        if addr in (0x344, 0x144):
            continue
        words = [0x800000b7, 0x30109073]
        if addr == 0x104:
            words.append(0x30315073)
        if addr != 0x301:
            words.append(addr << 20 | 0x15073)
        words.append(addr << 20 | 0x2173)
        value = 0x80000000 if addr == 0x301 else 2
        yield f"read_wide_{addr:03x}", words, [28] + earlier.get(addr, []), value, 0
    yield "read_narrow", [0x400000b7, 0x30109073, 0x34015073, 0x34002173], [28], 2, 2
    yield "read_wide_zero", [0x800000b7, 0x30109073, 0x34002173], [28], 0, 0
    yield "read_wide_x0", [0x800000b7, 0x30109073, 0x34015073, 0x34002073], [28], 0, 0


def csr_read(case):
    name, words, prior, dut, ref = case
    args = [f"+i{i}={word:08x}" for i, word in enumerate(words + [0x13] * (4 - len(words)))]
    failed = [69, 70] if dut != ref else []
    log = check(name, args, prior + failed)
    pc = 4 * (len(words) - 1)
    marker = f"pc={pc:08x} insn={words[-1]:08x} excp=0 irq=0 NPC={pc+4:08x}/{pc+4:08x}"
    before, found, after = log.partition(marker)
    if not found or before.count("%Error:") != len(prior) or not after.splitlines()[0].endswith(
            f"RD={dut:08x}/{ref:08x}"):
        raise RuntimeError(f"{name} unexpected read or earlier failures, see {out / (name + '.log')}")
    return f"{name}: {' '.join(f'{word:08x}' for word in words)} earlier={prior} read={failed}"


def modify_cases():
    for command in (6, 7):
        for addr in (0x104, 0x105, 0x140, 0x141, 0x142, 0x143, 0x180, 0x302,
                     0x303, 0x304, 0x305, 0x340, 0x341, 0x342, 0x343):
            yield addr, command, 1, True
        # With MISA.C=0, setting bit 2 or clearing bit 2 leaves SEPC bit 1
        # dependent on the read. An operand of 2 overrides it.
        yield 0x141, command, 4, False
        yield 0x141, command, 2, False
        yield 0x340, command, 2, True
        yield 0x300, command, 4, True
        yield 0x100, command, 4, True


def reserved_cases():
    for bit in (10, 14, *range(16, 32)):
        value = 1 << bit
        load = (value | 0xb7) if bit >= 12 else (value << 20 | 0x93)
        yield f"medeleg_bit{bit}", load, 0x30209073, [42]
    yield "status_bit6", 0x04000093, 0x30009073, [33, 49]
    yield "status_mpp2", 0x000010b7, 0x30009073, [33, 49]
    yield "status_sd", 0x000060b7, 0x10009073, [33, 49]
    yield "status_returned", 0x000060b7, 0x30009173, [33, 49]


def reserved(case):
    name, load, write, expected = case
    log = check(name, [f"+i0={load:08x}", f"+i1={write:08x}", "+i2=13", "+i3=13"], expected)
    before, found, _ = log.partition(f"pc=00000004 insn={write:08x} excp=0 irq=0")
    if not found or "%Error:" in before:
        raise RuntimeError(f"{name} unexpected write trace")
    return f"{name}: {load:08x} {write:08x} write={expected}"


def modify(case):
    addr, command, imm, wide = case
    name = f"modify_{addr:03x}_{command}_{imm}_{int(wide)}"
    words = [0x800000b7, 0x30109073] if wide else []
    if addr == 0x104:
        words.append(0x30315073)
    old = 4 if addr in (0x341, 0x305) else 2
    words += [addr << 20 | old << 15 | 0x5073, addr << 20 | imm << 15 | command << 12 | 0x73]
    prior = [28] if wide else []
    errors = {0x104: [38, 50], 0x100: [33, 49], 0x300: [33, 49]}.get(addr, cases[addr])
    failed = errors if old & ~imm else []
    args = [f"+i{i}={word:08x}" for i, word in enumerate(words + [0x13] * (4 - len(words)))]
    log = check(name, args, prior + failed)
    pc = 4 * (len(words) - 1)
    before, found, after = log.partition(f"pc={pc:08x} insn={words[-1]:08x} excp=0 irq=0")
    if not found or before.count("%Error:") != len(prior):
        raise RuntimeError(f"{name} unexpected earlier assertions")
    if addr == 0x340:
        actual = old | imm if command == 6 else old & ~imm
        ref = imm if command == 6 else 0
        if f"MSCRATCH={actual:08x}/{ref:08x}" not in after.splitlines()[0]:
            raise RuntimeError(f"{name} unexpected modified value")
    return f"{name}: {' '.join(f'{word:08x}' for word in words)} earlier={prior} modify={failed}"


def pin_write_cases():
    # A MIP write supplies the reference SEIP bit, whereas writes to
    # SIP and other addresses preserve the pre-retirement SEIP bit.
    for addr in (0x344, 0x144, 0x340):
        for edge in ("rise", "fall"):
            for t in (26, 27, 28):
                args = [f"+rise={t}"] if edge == "rise" else ["+rise=15", f"+fall={t}"]
                dut = int((t <= 27) == (edge == "rise")) << 9
                ref = 0 if addr == 0x344 else int((t < 27) == (edge == "rise")) << 9
                yield f"write_{addr:03x}_{edge}_{t}", [addr << 20 | 0x5073], args, [], dut, ref

    prefix = [0x800000b7, 0x30109073]
    for command in (6, 7):
        for bit in (1, 5, 9):
            words = [(1 << (bit + 20)) | 0x113, 0x34411073, 0x34408073 | command << 12]
            yield f"mip_bit{bit}_{command}", words, [], [], 1 << bit, 1 << bit
            yield f"mip_wide_bit{bit}_{command}", prefix + words, [], [28], 1 << bit, 0
        for delegate in (0, 2):
            words = prefix + [0x30305073 | delegate << 15, 0x34415073, 0x14408073 | command << 12]
            yield f"sip_wide_{delegate}_{command}", words, [], [28], 2, 2 - delegate
    for t in (95, 99, 100):
        words = prefix + [0x34015073, 0x3440e073]
        yield f"mip_wide_pin_{t}", words, ["+combined_irq", f"+rise={t}"], [28], int(t <= 99) << 9, 0


def pin_write(case):
    name, words, extra, prior, dut, ref = case
    args = [f"+i{i}={word:08x}" for i, word in enumerate(words + [0x13] * (4 - len(words)))]
    failed = [37, 51] if dut != ref else []
    log = check(name, args + extra, prior + failed)
    pc = 4 * (len(words) - 1)
    before, found, after = log.partition(f"pc={pc:08x} insn={words[-1]:08x} excp=0 irq=0")
    if not found or before.count("%Error:") != len(prior) or (
            f"MIP={dut:08x}/{ref:08x}" not in after.splitlines()[0]):
        raise RuntimeError(f"{name} unexpected MIP write trace")
    return f"{name}: {' '.join(f'{word:08x}' for word in words)} earlier={prior} write={failed}"


def observe():
    args = ["+observe=90", "+i0=800000b7", "+i1=30109073", "+i2=34015073", "+i3=34002173"]
    log = check("read_wide_observe", args, [69, 70])
    slots = re.findall(r"cycle=(\d+) ROB=01 .*sel=(\d)", log)
    if slots[:4] != [("27", "1"), ("45", "1"), ("72", "1"), ("99", "0")] or not re.search(
            r"cycle=100 pc=0000000c insn=34002173 .*RD=00000002/00000000", log):
        raise RuntimeError("Unexpected observer or first MSCRATCH read")
    return "read_wide_observe: slot1 before cycle 90, then slot0 assertions=[69, 70]"


with ThreadPoolExecutor(max_workers=int(os.getenv("SIM_JOBS", "4"))) as pool:
    for result in pool.map(simulate, runs):
        print(result, flush=True)
    cases_seip = [(insn, edge, t) for insn in (0x00100093, 0x340020f3, 0x344020f3)
                  for edge in ("rise", "fall") for t in (26, 27, 28)]
    for result in pool.map(seip, cases_seip):
        print(result, flush=True)
    machine_cases = [(pin, insn, edge, t) for pin in (7, 11) for edge in ("rise", "fall")
                     for insn in (0x344020f3, 0x34402073, 0x340020f3)
                     for t in ((25, 26, 27) if insn == 0x344020f3 else (26,))]
    for result in pool.map(machine_pin, machine_cases):
        print(result, flush=True)
    for result in pool.map(csr_read, read_cases()):
        print(result, flush=True)
    for result in pool.map(modify, modify_cases()):
        print(result, flush=True)
    for result in pool.map(reserved, reserved_cases()):
        print(result, flush=True)
    print(observe(), flush=True)
    for result in pool.map(pin_write, pin_write_cases()):
        print(result, flush=True)
