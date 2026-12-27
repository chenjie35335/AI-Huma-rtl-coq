"""Check the LDQ PA low bits and final offset criterion on abstract RV32 words."""
import subprocess

query = ["""(set-logic QF_BV)
(declare-const va (_ BitVec 32))
(declare-const old (_ BitVec 32))
(declare-const pte (_ BitVec 32))
(declare-const raw (_ BitVec 32))
(declare-const valid Bool)
(declare-const hit Bool)
(define-fun off ((x (_ BitVec 32))) (_ BitVec 2) ((_ extract 1 0) x))
(define-fun inv ((v Bool) (x (_ BitVec 32))) Bool
  (= (off x) (ite v (off va) #b00)))
(define-fun lane ((x (_ BitVec 32))) (_ BitVec 32)
  (bvlshr raw (concat #b000000000000000000000000000 (off x) #b000)))
"""]
cases = []


def test(name, expr, expected="unsat"):
    cases.append((name, expected))
    query.extend(["(push)", f"(assert {expr})", "(check-sat)", "(pop)"])


for size in [12, 22, 32]:
    addr = ("va" if size == 32 else
            f"(concat ((_ extract 31 {size}) pte) ((_ extract {size-1} 0) va))")
    # First AG acceptance clears the row unless a translation arrives with it.
    for first in [True, False]:
        prev = "#x00000000" if first else "old"
        ready = "false" if first else "valid"
        test((size, first), f"""(and (inv valid old)
          (not (inv (or hit {ready}) (ite hit {addr} {prev}))))""")

query.append("(assert (inv valid old))")
for width, sign in [(8, True), (8, False), (16, True), (16, False), (32, False)]:
    ext = "sign_extend" if sign else "zero_extend"

    def extract(x):
        return f"((_ {ext} {32-width}) ((_ extract {width-1} 0) (lane {x})))"

    for offset in range(0, 4, width // 8):
        aligned = f"(= (off va) (_ bv{offset} 2))"
        matches = f"(= {extract('old')} {extract('va')})"
        guard = "true" if offset == 0 else (
            f"(or valid (= ((_ extract {width-1} 0) raw) "
            f"((_ extract {width-1} 0) (lane va))))")
        test((width, sign, offset), f"(and {aligned} (xor {matches} {guard}))")
        if offset:
            test((width, sign, offset, "first return"),
                 f"(and {aligned} (not valid) (not {matches}))", "sat")

# Recheck with the AGU and replay invariants proved by PipelineLoadFinalSample.exclusive.
# Only state 2 needs an L2 request to reach DCW in the response cycle.
query.append("""(declare-const state (_ BitVec 4))
(declare-const l2 Bool)
(declare-const agu Bool)
(declare-const replay Bool)
(declare-const cached Bool)
(assert (=> hit (or agu replay)))
(assert (=> agu (= state #x1)))
(assert (=> replay (and (= state #x2) (not l2))))
(assert (=> cached (or (= state #x3) (and (= state #x2) l2))))
""")
test("same row response and translation", "(and cached hit)")
query.append("(assert (and cached (or valid hit)))")
test("registered DCW response", "(= state #x3)", "sat")
test("L2 response", "(= state #x2)", "sat")
test("invalid prior PA", "(not valid)")
for offset in range(4):
    test(("registered lane", offset),
         f"(and (= (off va) (_ bv{offset} 2)) (distinct (lane old) (lane va)))")

answers = subprocess.check_output(["z3", "-in"], text=True, input="\n".join(query))
for (case, expected), result in zip(cases, answers.splitlines(), strict=True):
    if result != expected:
        raise RuntimeError((case, result, expected))
print(f"PASS {len(cases)} LDQ checks including 8 untimed witnesses and 2 feasible timing controls")
