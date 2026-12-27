"""Check RV32M constant-result cases used by PipelineIntegerGrant.long_fixed."""
import subprocess

zero = "#x00000000"
ones = "#xffffffff"
checks = []


def check(name, expr, expected=zero, status="unsat"):
    checks.append((name, f"(assert (distinct {expr} {expected}))", status))


for a, b in [(zero, "x"), ("x", zero)]:
    check("MUL", f"(bvmul {a} {b})")
    for name, left, right in [("MULH", "sign", "sign"), ("MULHU", "zero", "zero"),
                              ("MULHSU", "sign", "zero")]:
        product = f"(bvmul ((_ {left}_extend 32) {a}) ((_ {right}_extend 32) {b}))"
        check(name, f"((_ extract 63 32) {product})")

# Signed SMT division by zero depends on the sign. RV32 returns all ones.
check("DIV", f"(rvdiv x {zero})", ones)
check("DIVU", f"(bvudiv x {zero})", ones)
for op in ["bvsrem", "bvurem"]:
    check(op, f"({op} {zero} x)")
    check(op, f"({op} x x)")
    check(op + " nonconstant zero divisor", f"({op} x {zero})", status="sat")
for op in ["rvdiv", "bvudiv"]:
    check(op + " same inputs at zero", f"({op} x x)", "#x00000001", "sat")

query = """(set-logic QF_BV)
(declare-const x (_ BitVec 32))
(define-fun rvdiv ((a (_ BitVec 32)) (b (_ BitVec 32))) (_ BitVec 32)
  (ite (= b #x00000000) #xffffffff (bvsdiv a b)))
"""
query += "".join(f"(push)\n{expr}\n(check-sat)\n(pop)\n" for _, expr, _ in checks)
out = subprocess.run(["z3", "-in"], input=query, text=True, capture_output=True, check=True)
for (name, expr, expected), status in zip(checks, out.stdout.splitlines(), strict=True):
    if status != expected:
        raise SystemExit(f"{name} {expr} expected {expected}, got {status}")
    print(name, status)
