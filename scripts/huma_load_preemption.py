"""WB3 arbitration abstraction for one final LDQ row, independent of payloads.

hit means a qualified DCL response (including row and replay qualification).
own and other describe WBD to this row or a different row.  The row's
readiness follows from the existence of a participant.  No timing model
is assumed here, so SAT only indicates a possible arbitration pattern.
"""
from subprocess import run

ports = range(14, 18)
query = ["(set-logic QF_LIA)"]
tests = []
for i in ports:
    for name in ("hit", "own", "other"):
        query.append(f"(declare-const {name}{i} Bool)")
    query += [f"(assert (not (and own{i} other{i})))",
              f"(define-fun issue{i} () Bool (or own{i} (and hit{i} (not other{i}))))"]
hits = "(or " + " ".join(f"hit{i}" for i in ports) + ")"
count = "(+ " + " ".join(f"(ite issue{i} 1 0)" for i in ports) + ")"
own = "(+ " + " ".join(f"(ite own{i} 1 0)" for i in ports) + ")"
# One accepted L1 source per row. Simultaneous WBD and DCL would
# require a second, higher-priority L1 action targeting the same row.
query += [f"(assert (<= {own} 1))", f"(assert (=> {hits} (= {own} 0)))",
          f"(assert (> {count} 0))"]


def check(name, expr, expected="unsat"):
    tests.append((name, expected))
    query.extend(["(push)", f"(assert {expr})", "(check-sat)", "(pop)"])


check("forward-only", f"(and (not {hits}) (> {count} 1))")
for i in ports:
    winner = f"(and hit{i} " + " ".join(f"(not hit{j})" for j in ports if j > i) + ")"
    check((i, "unblocked"), f"(and {winner} (not other{i}) (not issue{i}))")
    check((i, "same row"), f"(and {winner} own{i})")
    for size in range(1, 5):
        check((i, size), f"(and {winner} other{i} (= {count} {size}))",
              "sat" if size <= i - 14 else "unsat")

result = run(["z3", "-in"], input="\n".join(query), text=True, capture_output=True, check=True)
for (name, expected), actual in zip(tests, result.stdout.splitlines(), strict=True):
    if expected != actual:
        raise AssertionError((name, expected, actual))
print(f"{len(tests)} checks passed")
