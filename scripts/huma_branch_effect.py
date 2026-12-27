"""Check RV32 control-flow effects under a changed issue decision."""
import subprocess


def check():
    query = ["(set-logic QF_BV)", "(set-option :timeout 15000)"]
    for var in ("pc", "imm", "a", "b", "x", "y"):
        query.append(f"(declare-const {var} (_ BitVec 32))")
    checks = []

    def expect(name, formula, result="unsat"):
        checks.append((name, result))
        query.extend(["(push)", f"(assert {formula})", "(check-sat)", "(pop)"])

    for branch, test in [("beq", "="), ("bne", "distinct"), ("blt", "bvslt"),
                         ("bge", "bvsge"), ("bltu", "bvult"), ("bgeu", "bvuge")]:
        actual, ref = f"({test} a b)", f"({test} x y)"
        paths = "(bvadd pc imm) (bvadd pc #x00000004)"
        same = f"(= (ite {actual} {paths}) (ite {ref} {paths}))"
        expect(branch, f"(and (xor {actual} {ref}) (xor {same} (= imm #x00000004)))")

    query.extend(["(define-fun u () (_ BitVec 32) (bvadd a imm))",
                  "(define-fun v () (_ BitVec 32) (bvadd b imm))",
                  "(define-fun ok () Bool (= ((_ extract 31 1) u) ((_ extract 31 1) v)))",
                  "(define-fun delta () (_ BitVec 32) (bvadd (bvsub a b) (bvand v #x00000001)))"])
    expect("jalr", "(xor ok (bvult delta #x00000002))")
    for carry in ("bvult", "bvuge"):
        for parity in (0, 1):
            expect(f"{carry}-{parity}", f"(and (distinct a b) ok ({carry} v b) "
                   f"(= ((_ extract 0 0) v) #b{parity}))", "sat")
    results = subprocess.check_output(["z3", "-in"], input="\n".join(query), text=True).splitlines()
    if results != [result for _, result in checks]:
        raise RuntimeError((checks, results))
    print("PASS six branch effects, JALR delta and four parity/wrap witnesses")


if __name__ == "__main__":
    check()
