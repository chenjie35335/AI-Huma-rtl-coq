"""Check the isolated cache response criterion for the five RV32 loads."""
import subprocess


def check():
    tests = ["(set-logic QF_BV)", "(declare-const data (_ BitVec 32))"]
    cases = []
    for width, signed in [(8, True), (8, False), (16, True), (16, False), (32, False)]:
        kind = "sign_extend" if signed else "zero_extend"
        for src in range(4):
            for dst in range(4):
                pieces = [f"((_ extract {width-1} 0) (bvlshr data (_ bv{8*i} 32)))"
                          for i in (src, dst)]
                a, b = [f"((_ {kind} {32-width}) {x})" for x in pieces]
                pred = "true" if src == dst else f"(= {pieces[0]} {pieces[1]})"
                tests += ["(push)", f"(assert (xor (= {a} {b}) {pred}))", "(check-sat)", "(pop)"]
                cases.append((width, signed, src, dst))
    results = subprocess.check_output(["z3", "-in"], input="\n".join(tests), text=True).splitlines()
    if results != ["unsat"] * len(cases):
        raise RuntimeError((len(results), [c for c, r in zip(cases, results) if r != "unsat"]))
    print(f"PASS {len(cases)} isolated cache offset cases, arbitrary 32-bit data")


if __name__ == "__main__":
    check()
