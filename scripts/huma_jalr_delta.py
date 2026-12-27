"""Check JALR target equality for distinct WB3 values with one-way bit changes."""
from subprocess import run

query = """
(set-logic QF_BV)
(declare-const a (_ BitVec 32))
(declare-const b (_ BitVec 32))
(declare-const c (_ BitVec 32))
(define-fun target ((x (_ BitVec 32))) (_ BitVec 32) (bvand (bvadd x c) #xfffffffe))
(define-fun same () Bool (= (target a) (target b)))
(define-fun step () Bool (and (= a (bvadd b #x00000001)) (= ((_ extract 0 0) (bvadd b c)) #b0)))
(define-fun wrap () Bool (and (= a #xffffffff) (= b #x00000000) (= ((_ extract 0 0) c) #b1)))
(assert (distinct a b))
(push)
(assert (= (bvor a b) a))
"""
cases = [
    ("(xor same (or step wrap))", "unsat"),
    ("(and same step)", "sat"),
    ("(and same wrap)", "sat"),
    ("(and same (not (or step wrap)))", "unsat"),
]
for expr, _ in cases:
    query += f"(push) (assert {expr}) (check-sat) (pop)\n"
query += "(pop) (assert (and same (not (or step wrap)))) (check-sat)\n"
results = run(["z3", "-in"], input=query, text=True, capture_output=True, check=True)
expected = [expected for _, expected in cases] + ["sat"]
if results.stdout.split() != expected:
    raise AssertionError(results.stdout)
print("5 JALR delta checks passed")
