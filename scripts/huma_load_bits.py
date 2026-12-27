"""Independent QF_BV check of the WB3 collision criterion, after lane extraction."""
from itertools import combinations
from subprocess import run

ports = ["p14", "p15", "p16", "p17"]
query = ["(set-logic QF_BV)"]
query += [f"(declare-const {p} (_ BitVec 32))" for p in ports + ["target"]]
cases = []


def test(name, condition, expected="unsat"):
    cases.append((name, expected))
    query.extend(["(push)", f"(assert {condition})", "(check-sat)", "(pop)"])


for n in range(2, 5):
    for lanes in combinations(ports, n):
        combined = f"(bvor {' '.join(lanes)})"
        collision = f"(not (= {' '.join(lanes)}))"
        equal = f"(= {combined} target)"
        test((lanes, "zero"), f"(and {collision} {equal} (= target #x00000000))")
        for winner in lanes:
            extra = " ".join(f"(= (bvand {p} (bvnot target)) #x00000000)"
                             for p in lanes if p != winner)
            test((lanes, winner),
                 f"(and {collision} (= {winner} target) (xor {equal} (and {extra})))")

# Neither different inputs nor the absence of a matching lane implies corruption.
test("absorbed", "(and (distinct p14 p15) (= (bvor p14 p15) p15))", "sat")
test("complementary", "(and (distinct p14 p15 target) (= (bvor p14 p15) target))", "sat")
# The two values observed in the retry test introduce distinct extra bits.
test("retry", "(or (= (bvor #x80000400 #x80000040) #x80000400) "
              "(= (bvor #x80000400 #x80000040) #x80000040))")
out = run(["z3", "-in"], input="\n".join(query), text=True, capture_output=True, check=True)
for (case, want), got in zip(cases, out.stdout.splitlines(), strict=True):
    if got != want:
        raise SystemExit(f"{case}: expected {want}, got {got}")
print(f"{len(cases)} cases passed")
