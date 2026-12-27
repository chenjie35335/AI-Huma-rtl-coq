"""Check the split_reply boundary for preempted WB3 winners, ignoring timing."""
from subprocess import run

cases = []
for width in (8, 16, 32):
    sort = f"(_ BitVec {width})"
    zero = f"(_ bv0 {width})"
    for winner in range(15, 18):
        ports = range(14, winner)
        query = ["(set-logic QF_BV)", f"(declare-const target {sort})"]
        merged = zero
        for i in ports:
            query += [f"(declare-const v{i} {sort})", f"(declare-const en{i} Bool)",
                      f"(assert (=> en{i} (distinct v{i} target)))"]
            merged = f"(bvor {merged} (ite en{i} v{i} {zero}))"
        query += ["(assert (or " + " ".join(f"en{i}" for i in ports) + "))",
                  f"(assert (= target {merged}))"]
        for uniform in (False, True):
            commands = query.copy()
            if uniform:
                commands.extend(f"(assert (=> (and en{i} en{j}) (= v{i} v{j})))"
                                for i in ports for j in ports if i < j)
            result = run(["z3", "-in"], input="\n".join(commands + ["(check-sat)"]),
                         text=True, capture_output=True, check=True).stdout.strip()
            expected = "unsat" if uniform or winner == 15 else "sat"
            if result != expected:
                raise AssertionError((width, winner, uniform, expected, result))
            cases.append(result)
print(f"{len(cases)} split reply checks passed")
