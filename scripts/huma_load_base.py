"""Check Load base cancellation and device offsets in the RV32/Sv32 address model."""
import subprocess


def check():
    for width in (12, 22, 32):
        mask = f"(_ bv{(1 << width) - 1} 32)"
        tests = ["(set-logic QF_BV)", "(set-option :timeout 15000)"]
        for name in ("x", "y", "imm", "leaf"):
            tests.append(f"(declare-const {name} (_ BitVec 32))")
        for v in ("x", "y"):
            tests.append(f"(define-fun va{v} () (_ BitVec 32) (bvadd {v} imm))")
            tests.append(f"(define-fun pa{v} () (_ BitVec 32) "
                         f"(bvor (bvand leaf (bvnot {mask})) (bvand va{v} {mask})))")
        same = f"(= (bvand x {mask}) (bvand y {mask}))"
        checks = [
            (f"(xor (= pax pay) {same})", "unsat"),
            ("(and (= pax pay) (distinct ((_ extract 1 0) vax) ((_ extract 1 0) vay)))", "unsat"),
            ("(and (= pax pay) (distinct x y))", "sat" if width < 32 else "unsat"),
            ("(and (bvult vax x) (bvuge vay y) (distinct pax pay))", "sat"),
        ]
        for expr, _ in checks:
            tests += ["(push)", f"(assert {expr})", "(check-sat)", "(pop)"]
        result = subprocess.check_output(["z3", "-in"], input="\n".join(tests), text=True).splitlines()
        if result != [r for _, r in checks]:
            raise RuntimeError((width, result))
        print(f"PASS {width} bits, cancellation, offset, aliasing and wraparound")


if __name__ == "__main__":
    check()
