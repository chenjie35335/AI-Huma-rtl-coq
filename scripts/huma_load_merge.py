"""Equivalence of WB3 cache data OR and OR over only the requested bytes."""
from subprocess import run

words = ["a", "b", "c", "d"]
query = ["(set-logic QF_BV)"] + [
    f"(declare-const {x} (_ BitVec 32))" for x in words + ["target"]
]
cases = []
for width, signed in [(8, True), (8, False), (16, True), (16, False), (32, False)]:
    for off in range(5 - width // 8):
        def piece(x):
            return f"((_ extract {8*off+width-1} {8*off}) {x})"

        def extended(x):
            op = "sign_extend" if signed else "zero_extend"
            return f"((_ {op} {32-width}) {piece(x)})"

        for n in range(1, 5):
            merged = words[0]
            for w in words[1:n]:
                merged = f"(bvor {merged} {w})"
            values = list(map(extended, words[:n]))
            result = values[0]
            for w in values[1:]:
                result = f"(bvor {result} {w})"
            cases.append((width, signed, off, n))
            query.extend(["(push)", f"(assert (xor (= {result} {extended('target')}) "
                          f"(= {piece(merged)} {piece('target')})))", "(check-sat)", "(pop)"])
out = run(["z3", "-in"], input="\n".join(query), text=True, capture_output=True, check=True)
for case, result in zip(cases, out.stdout.splitlines(), strict=True):
    if result != "unsat":
        raise AssertionError((case, result))
print(f"{len(cases)} cache merge checks passed")
