"""Shared combinational Yosys/Z3 checks for the RV32 reference model."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess
import sys

from huma_invariants import specialize

sys.path.insert(0, "build/huma_deps")
from pyosys import libyosys as yosys

REF = Path("verification/reference/CheckerWithAction.sv")


def connect(pins):
    header = REF.read_text().split("module RiscvTrans(", 1)[1].split(");", 1)[0]
    ports = re.findall(r"^  input\s+(?:\[[^\]]+\]\s*)?(\w+)", header, re.M)
    assert set(pins) <= set(ports) and len(ports) == len(set(ports))
    return ",\n".join(f".{p}({pins.get(p, '0')})" for p in ports)


def wire(name):
    return f"|Direct_n {name}@0|"


def check(out, name, tests, violations, signals, dut=""):
    """Require UNSAT for violations, SAT with concrete traces for all covers."""
    src = out / "Direct.sv"
    model = out / "direct.smt2"
    design = yosys.Design()
    for cmd in (f"read_slang --top Direct -DSYNTHESIS -Wno-unconnected-output-port {dut} {REF} {src}",
                "prep -top Direct -flatten", "check -assert", f"write_smt2 -stbv -wires {model}"):
        yosys.run_pass(cmd, design)
    smt = model.read_text()
    assert "yosys-smt2-register" not in smt
    assert all(f"(define-fun |Direct_{k}| ((state |Direct_s|)) Bool true)" in smt for k in "hiu")
    base = "(set-logic QF_BV)\n" + specialize(smt, "Direct", 0, 0) + "\n"
    assert violations and violations < tests.keys()
    (out / f"{name}.smt2").write_text(base + "".join(
        f"(push 1)\n(assert {q})\n(check-sat)\n(pop 1)\n" for q in tests.values()))

    def solve(q):
        return subprocess.check_output(["z3", "-in"], input=base+f"\n(assert {q})\n(check-sat)\n",
                                       timeout=90, text=True).strip()

    with ThreadPoolExecutor(8) as workers:
        answers = list(workers.map(solve, tests.values()))
    print(dict(zip(tests, answers)))
    (out / f"{name}.answers").write_text("".join(f"{k} {v}\n" for k, v in zip(tests, answers)))
    if answers != ["unsat" if k in violations else "sat" for k in tests]:
        sys.exit(f"Unexpected {name} result, inspect {out}/{name}.answers")

    values = " ".join(map(wire, signals.split()))
    witness = out / "cover.smt2"
    witness.write_text(base+"".join(
        f'(echo "{key}")\n(push 1)\n(assert {q})\n(check-sat)\n(get-value ({values}))\n(pop 1)\n'
        for key, q in tests.items() if key not in violations))
    trace = subprocess.check_output(["z3", str(witness)], timeout=60, text=True)
    assert trace.splitlines().count("sat") == len(tests) - len(violations)
    (out / "cover.traces").write_text(trace)

