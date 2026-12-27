"""Screen wait1 candidates on one powered, valid isu_iq_store row.

Abstract other readiness gates by allowing any unblocked issue. Enqueue
uses six ports. Subsequent cycles preserve ownership unless stated otherwise.
The cancel bit here already includes src1_en. No solver result enters Rocq.
"""
import subprocess

def query(name, body, expected):
    result = subprocess.run(["z3", "-in"], text=True, capture_output=True,
                            input="(set-logic QF_BV)\n" + body + "\n(check-sat)\n",
                            timeout=10, check=True).stdout.strip()
    print(name, result)
    if result != expected:
        raise RuntimeError((name, expected, result))

def trace(depth, replace=False):
    model = """(declare-const hit (_ BitVec 6))
(declare-const enq (_ BitVec 6))
(assert (not (= hit #b000000)))
(assert (= (bvand hit (bvsub hit #b000001)) #b000000))
(define-fun w0 () Bool (not (= (bvand hit enq) #b000000)))
"""
    for i in range(depth):
        hold = f"(and block{i} (not a{i}))"
        if replace and i == depth - 1:
            model += "(declare-const new_enq (_ BitVec 6))\n"
            hold = "(not (= (bvand hit new_enq) #b000000))"
        model += f"""(declare-const c{i} Bool)
(declare-const a{i} Bool)
(define-fun block{i} () Bool (or w{i} c{i}))
(define-fun w{i+1} () Bool {hold})
"""
    return model

def check():
    for n in (1, 2, 4, 8, 16):
        base = trace(n)
        # If ready at the end, any earlier block must have a wake in its suffix.
        bad = " ".join(f"(and block{i} (not (or " +
                       " ".join(f"a{k}" for k in range(i, n)) + ")))"
                       for i in range(n))
        query(f"suffix_{n}", base + f"(assert (and (not w{n}) (or {bad})))", "unsat")
    base = trace(2)
    query("wake_is_not_permanent", base+"(assert (and a0 c1 w2))", "sat")
    query("cancel_blocks_now", base+"(assert (and c0 a0 (not block0)))", "unsat")
    query("same_cycle_recovery", base+"(assert (and c0 a0 (not block1)))", "sat")
    query("strictly_later_wake_too_strong", base+"(assert (and c0 (not a1) (not w2)))", "sat")
    query("unselected_busy", base+"(assert (and (not w0) (not (= enq #b000000))))", "sat")
    query("replacement_breaks_history", trace(1, True)+"(assert (and w0 (not a0) (not w1)))", "sat")

if __name__ == "__main__":
    check()
