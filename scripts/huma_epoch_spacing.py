#!/usr/bin/env python3
"""Screen repeated four-bit LDQ epochs on a powered interval using Z3.

Cycle zero and cycle n both launch. Compare their post-edge tags.
This projection retains PipelineEpochStep.step, and optionally the
PipelineEpochResident.disjoint and PipelineEpochGap.spacing conclusions.
SAT here is not a reachability witness for the complete pipeline.
"""
import subprocess


def check(n, policy, expect, irregular=False, goal="true", endpoints=True):
    lines = ["(set-logic QF_LIA)", "(declare-const base Int)",
             "(assert (and (<= 0 base) (< base 16)))"]
    for t in range(n+1):
        lines.extend([f"(declare-const a{t} Int)", f"(declare-const l{t} Int)",
                      f"(assert (and (<= 0 a{t} 1) (<= 0 l{t} 1)))",
                      f"(define-fun p{t} () Int (+ a{t} l{t}))"])
        if policy != "free":
            lines.append(f"(assert (<= p{t} 1))")
        if t and policy in ("gap", "distinct", "hold"):
            lines.append(f"(assert (<= (+ p{t-1} p{t}) 1))")
        if t >= 2 and policy in ("distinct", "hold"):
            for kind in ("l", "a"):
                lines.append(f"(assert (<= (+ {kind}{t-2} {kind}{t}) 1))")
            if policy == "hold":
                # PipelineEpochNonempty.safe rules out L followed by A at +2.
                lines.append(f"(assert (<= (+ l{t-2} a{t}) 1))")
        if policy == "hold" and t >= 4 and n > 4:
            window = " ".join(f"p{i}" for i in range(t-4,t+1))
            lines.append(f"(assert (<= (+ {window}) 2))")
    lines.append(f"(assert {goal})")
    events = " ".join(f"p{t}" for t in range(n+1))
    if endpoints:
        lines += [f"(assert (= l0 l{n} 1))",
                  f"(assert (= (mod (+ base p0) 16) (mod (+ base {events}) 16)))"]
    if irregular:
        regular = " ".join(f"(= p{t} {1-t%2})" for t in range(n+1))
        lines.append(f"(assert (not (and {regular})))")
    lines.append("(check-sat)")
    if expect == "sat":
        lines.append(f"(get-value ({events}))")
    result = subprocess.run(["z3", "-in", "-T:15"], input="\n".join(lines),
                            text=True, capture_output=True, check=True)
    actual = result.stdout.splitlines()[0]
    print(policy, n, "off-pattern" if irregular else goal, actual)
    if actual != expect:
        raise RuntimeError(result.stdout + result.stderr)


if __name__ == "__main__":
    for policy, limit in [("free", 8), ("disjoint", 16), ("gap", 32)]:
        for distance in range(1, limit+1):
            check(distance, policy, "sat" if distance == limit else "unsat")
    check(32, "gap", "unsat", irregular=True)
    check(33, "gap", "sat", irregular=True)

    # At minimum distance, even the types of the pulses are fixed.
    pattern = " ".join(f"(= {'l' if t%4==0 else 'a'}{t} 1)" for t in range(0,33,2))
    check(32, "distinct", "sat")
    check(32, "distinct", "unsat", goal=f"(not (and {pattern}))")
    check(33, "distinct", "sat", goal="(= a2 0)")
    # Verify the sliding window cut over all five-tick sequences first.
    check(4, "hold", "unsat", goal="(> (+ p0 p1 p2 p3 p4) 2)", endpoints=False)
    for n in range(32, 41):
        check(n, "hold", "sat" if n == 40 else "unsat")

    regular = " ".join([f"(= l{t} 1)" for t in range(0,41,5)] +
                       [f"(= a{t} 1)" for t in range(3,40,5)])
    check(40, "hold", "unsat", goal=f"(not (and {regular}))")

    # Check the one-step amortized bound on every four-cycle window.
    # Credit at the end of slot t is -1 for a launch and 0 for allocation.
    # Empty slots increase credit to a maximum of 2.
    def credit(t):
        return (f"(ite (= p{t} 1) (- l{t}) "
                f"(ite (= p{t-1} 1) (- 1 l{t-1}) (- 2 l{t-2})))")

    fast = "(ite (and (= l0 1) (= a3 1)) 1 0)"
    violation = f"(> (+ (* 3 p3) {credit(3)} (- {credit(2)})) (+ 1 {fast}))"
    check(3, "hold", "unsat", goal=violation, endpoints=False)

    # If the first update needs at least six cycles, a 43-cycle return
    # has exactly this allocation and launch pattern.
    start = "(= p1 p2 p3 p4 p5 0)"
    forced = " ".join([f"(= a{t} 1)" for t in range(6, 43, 5)] +
                      [f"(= l{t} 1)" for t in range(8, 44, 5)])
    check(43, "hold", "sat", goal=start)
    check(43, "hold", "unsat", goal=f"(and {start} (not (and {forced})))")

    # Compress an interval to its consecutive updates. In a single wrap
    # these are 16 gaps. A gap of two is only possible for A -> L.
    # Test the lower envelope by checking all bounds in one Z3 process.
    program = ["(set-logic QF_LIA)", "(declare-const t0 Int)",
               "(assert (= t0 0))", "(define-fun load0 () Bool true)"]
    for i in range(1, 17):
        program += [f"(declare-const t{i} Int)", f"(declare-const load{i} Bool)",
                    f"(define-fun gap{i} () Int (- t{i} t{i-1}))",
                    f"(assert (>= gap{i} (ite (and (not load{i-1}) load{i}) 2 3)))",
                    f"(define-fun quick{i} () Int "
                    f"(ite (and load{i-1} (not load{i}) (= gap{i} 3)) 1 0))"]
    program += ["(assert (and load16 (>= gap1 6)))",
                "(define-fun quick () Int (+ " +
                " ".join(f"quick{i}" for i in range(1, 17)) + "))"]
    queries = []
    for n in range(43, 51):
        for op, expected in [("<", "unsat"), ("=", "sat")]:
            program += ["(push 1)", f"(assert (and (= t16 {n}) ({op} quick {50-n})))",
                        "(check-sat)", "(pop 1)"]
            queries.append((n, op, 50-n, expected))
    results = subprocess.run(["z3", "-in", "-T:15"], input="\n".join(program),
                             text=True, capture_output=True, check=True).stdout.splitlines()
    if results != [q[-1] for q in queries]:
        raise RuntimeError(results)
    for n, op, bound, result in queries:
        print("compressed", n, "rapid", op, bound, result)

    # Project the absolute time of a non-mixed collision. k and r are
    # the two request stamps. Any older source consumes a distinct slot
    # in time, at least three cycles before k (EpochRest.skip).
    bounds = """
    (set-logic QF_LIA)
    (declare-const k Int)
    (declare-const r Int)
    (declare-const p Int)
    (declare-const direct Int)
    (declare-const remote Int)
    (assert (and (>= k 8) (> p r) (>= direct 0) (<= 0 remote 3)))
    (assert (=> (> remote 0) (>= k (+ 8 3))))
    (assert (or (and (>= k 48) (>= (- r k) 40))
                (>= (- r k) 80)
                (and (>= (- r k) 43) (>= (+ (- r k) direct remote) 50))))
    """
    probes = [("(< p 52)", "unsat")]
    for p in range(52, 60):
        for op, verdict in [("<", "unsat"), ("=", "sat")]:
            probes.append((f"(and (= p {p}) ({op} direct {59-p}))", verdict))
    for goal, verdict in probes:
        result = subprocess.run(["z3", "-in", "-T:5"],
                                input=bounds + f"(assert {goal})\n(check-sat)\n",
                                text=True, capture_output=True, check=True).stdout.strip()
        print("absolute", goal, result)
        if result != verdict:
            raise RuntimeError(result)
