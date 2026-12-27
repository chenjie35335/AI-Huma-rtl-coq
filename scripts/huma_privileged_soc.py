"""Check the first illegal privilege transition from reset on IdleSoc."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess


def cases():
    mret, sret, wfi, sfence = "30200073", "10200073", "10500073", "12000073"
    # Except for the first two loops, set MEPC to the word following MRET.
    for name, insn, mask in (("mret", mret, 0), ("sret", sret, 4),
                             ("wfi", wfi, 2), ("sfence", sfence, 1)):
        if insn in (mret, sret):
            yield name + "_loop", [insn], 55, 0, True
        else:
            yield name + "_m", [insn], 28, 4, False
        yield name + "_u", ["34145073", mret, insn], 82, {mret: 8, sret: 0}.get(insn, 12), True
        for flag in ([mask, 0] if mask else [0]):
            # LUI/ADDI form MPP=S and the optional TSR, TW or TVM bit.
            program = [f"{(flag << 20) + 0x10b7:08x}", "80008093", "30009073",
                       "341a5073", mret, insn]
            yield (name + ("_s_set" if flag else "_s"), program, 145,
                   {mret: 20, sret: 0}.get(insn, 24), bool(flag) or insn == mret)


def check(case):
    name, code, cycle, npc, denied = case
    args = [str(root / "obj/VIdleSoc"), "+verilator+error+limit+200", "+combined_irq", "+rise=300"]
    args += [f"+i{n}={insn}" for n, insn in enumerate(code)]
    log = subprocess.run(args, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                         check=True, timeout=120).stdout
    (root / f"privileged_{name}.log").write_text(log)
    commits = [(int(t), int(pc, 16), insn, int(exc), int(irq), int(dut, 16), int(ref, 16))
               for t, pc, insn, exc, irq, dut, ref in re.findall(
                   r"cycle=(\d+) pc=(\w+) insn=(\w+) excp=(.) irq=(.) NPC=(\w+)/(\w+)", log)
               if int(t) <= cycle]
    retired = code * 2 if name.endswith("_loop") else code
    assert [r[2] for r in commits] == retired, (name, commits)
    assert commits[-1] == (cycle, 4 * (len(code)-1), code[-1], 0, 0, npc, 0 if denied else npc), (name, commits)
    errors = [(int(t), ports.index(int(n))) for t, n in re.findall(
        r"\[(\d+)\] %Error: CheckerWithAction.sv:(\d+):", log) if int(t) <= 10*cycle+5]
    expected = (([24] if npc else []) + [25, 27, 33, 40, 49]) if denied else []
    assert errors == [(10*cycle+5, n) for n in expected], (name, errors)
    assert len(errors) == sum(int(t) <= 10*cycle+5 for t in re.findall(r"\[(\d+)\] %Error:", log))
    print(name, commits[-1], expected, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path, nargs="?", default=Path("build/huma-irq-soc"))
    root = parser.parse_args().root
    source = Path("verification/reference/CheckerWithAction.sv").read_text().splitlines()
    ports = [n for n, line in enumerate(source, 1) if line.startswith("      assert(")]
    assert len(ports) == 71
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(check, cases()))
