"""Check the exact domain where WB3 extension ignores all three funct3 bits."""
from subprocess import run

query = ["(set-logic QF_BV)", "(declare-const x (_ BitVec 32))"]
values = []
for fn in range(8):
    size = (8, 16, 32, 32)[fn & 3]
    ext = "zero_extend" if fn & 4 else "sign_extend"
    values.append("x" if size == 32 else
                  f"((_ {ext} {32-size}) ((_ extract {size-1} 0) x))")
same = "(= " + " ".join(values) + ")"
query += [f"(assert (xor {same} (bvult x #x00000080)))", "(check-sat)"]
result = run(["z3", "-in"], input="\n".join(query), text=True, capture_output=True, check=True)
if result.stdout.strip() != "unsat":
    raise SystemExit(result.stdout)
print("All eight WB3 extensions coincide iff the unsigned input is below 128.")
