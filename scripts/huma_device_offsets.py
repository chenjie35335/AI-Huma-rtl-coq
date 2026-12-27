"""Check the RV32 device response fixed points used by PipelineDeviceOffsets."""
import subprocess


def check():
    tests = ["(set-logic QF_BV)", "(declare-const z (_ BitVec 32))"]
    for width, signed in [(8, True), (8, False), (16, True), (16, False), (32, False)]:
        for src in range(4):
            for dst in range(4):
                lane = f"(bvlshr (bvshl z (_ bv{8*src} 32)) (_ bv{8*dst} 32))"
                def extend(x):
                    kind = "sign_extend" if signed else "zero_extend"
                    return f"((_ {kind} {32-width}) ((_ extract {width-1} 0) {x}))"
                pred = "(= z #x00000000)"
                if src == dst:
                    pred = f"(= z {extend('z')})" if width+8*dst <= 32 else f"(bvult z (_ bv{1<<(32-8*dst)} 32))"
                elif src < dst and signed and width+8*dst <= 32:
                    pred = f"(or {pred} (= z #xffffffff))"
                tests += ["(push)", f"(assert (xor (= z {extend(lane)}) {pred}))", "(check-sat)", "(pop)"]
    results = subprocess.check_output(["z3", "-in"], input="\n".join(tests), text=True).splitlines()
    if results != ["unsat"] * 80:
        raise RuntimeError([(i, r) for i, r in enumerate(results) if r != "unsat"])
    print("PASS 80 device offset cases, arbitrary 32-bit response")


if __name__ == "__main__":
    check()
