#!/usr/bin/env python3
"""Generate and screen local RV32 invariants over Yosys transitions with Z3."""
import fcntl
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor

RTL = Path("build/rv32/rtl")
OUT = Path("build/huma-invariants")
UNITS = {
    "isu_wake_src": "isu/isu_pkg isu/isu_alloc_chain isu/isu_wake_iter isu/isu_wake_mul isu/isu_wake_src",
    "lp_ldq_ent": "lsu/lsu_pkg lsu/lp_pkg lsu/lp_ovl lsu/lp_wk lsu/lp_ent_ms lsu/lp_ldq_ent",
    "BusyView": "dispatch/dis_pkg dispatch/dispatch_busy_table",
    "prf_bypass": "prf/prf_bypass",
}


def export(top):
    sys.path.insert(0, "build/huma_deps")
    from pyosys import libyosys as yosys
    sources = [RTL / "common" / (n + ".sv") for n in
               ("ttg_cfg_pkg", "ttg_first_set", "ttg_onehot_mux")]
    sources += [RTL / "backend" / (n + ".sv") for n in UNITS[top].split()]
    if top == "BusyView":
        wrapper = OUT / "BusyView.sv"
        wrapper.write_text("""module BusyView import ttg_cfg_pkg::*; import dis_pkg::*; (
 input logic clk, rst_n, input logic [TAG_NUM-1:0] cancel_v,
 input logic [NUM_WAKE-1:0] wake_valid, input logic [PRF_IDX_WIDTH-1:0] wake_preg [NUM_WAKE],
 input logic [NUM_SLOTS-1:0] set_valid, input logic [PRF_IDX_WIDTH-1:0] set_preg [NUM_SLOTS],
 output logic [3:0] current, cleared, written, cancelled);
 wire [TAG_NUM-1:0] busy_q;
 dispatch_busy_table dut (.*);
 for(genvar j=0;j<4;j++) begin
   localparam int I = j==3 ? 127 : j==2 ? 63 : j;
   assign current[j] = busy_q[I];
   assign cleared[j] = dut.wake_clear[I];
   assign written[j] = dut.dest_set[I];
   assign cancelled[j] = cancel_v[I];
 end
endmodule
""")
        sources.append(wrapper)
    design = yosys.Design()
    if len(sys.argv) == 4:
        # Independent SAT base and step, with named SV fields rather than SMT offsets.
        idx = int(sys.argv[3])
        assert top == "lp_ldq_ent" and 0 <= idx < 64
        sources.append(OUT / "LdqView.sv")
        for cmd in (f"read_slang --unroll-limit 200000 -DSYNTHESIS -DTTG_EBREAK_TRAP --top LdqView -G IDX={idx} " +
                    " ".join(map(str, sources)), "prep -flatten -top LdqView", "check -assert",
                    "sat -seq 2 -set-at 1 rst_n 0 -prove-skip 1 -prove invariant 1 -verify -timeout 30",
                    "sat -seq 2 -set-at 1 invariant 1 -prove-skip 1 -prove invariant 1 -verify -timeout 30"):
            yosys.run_pass(cmd, design)
        return
    param = " -G FU_NUM=27" if top == "prf_bypass" else ""
    for cmd in ("read_slang --unroll-limit 200000 -DSYNTHESIS -DTTG_EBREAK_TRAP --top " + top + param +
                " " + " ".join(map(str, sources)), "prep -flatten -top " + top,
                "check -assert", "techmap; opt -full; clean -purge" if top=="BusyView" else "opt -full", "dffunmap", "write_smt2 -stbv -wires " + str(OUT / (top + ".smt2"))):
        yosys.run_pass(cmd, design)


def generate(top):
    with (OUT / (top + ".log")).open("w") as log:
        subprocess.run([sys.executable, __file__, "--export", top], check=True,
                       stdout=log, stderr=subprocess.STDOUT)


if __name__ == "__main__" and sys.argv[1:2] == ["--export"]:
    export(sys.argv[2])
    sys.exit(0)

def eq(x, y):
    return f"(= {x} {y})"


def neg(x):
    return f"(not {x})"


def both(*xs):
    return "(and " + " ".join(xs) + ")"


def part(x, i, width):
    return f"((_ extract {(i+1)*width-1} {i*width}) {x})"


def bit(x, i):
    return eq(part(x, i, 1), "#b1")


# Slang flattens unpacked [0:N-1] with element zero at the MSB.
# The packed hit and valid masks have bit zero at the LSB.
def lane(x, i, width, count):
    return part(x, count-1-i, width)


def candidates(top, w):
    """A guard is a candidate antecedent, never a constraint on other queries."""
    if top == "prf_bypass":
        en = both(w("src_en"), neg(eq(w("src_preg"), "#b0000000")))
        out = w("rdata")
        yield "zero", neg(en), eq(out, "#x00000000")
        hits = [(bit(w(t+"_hits"), i), lane(w(t+"_result"), i, 32, n))
                for t, n in (("wb", 18), ("fu", 27)) for i in range(n)]
        yield "fallback", both(en, *(neg(h) for h, _ in hits)), eq(out, w("rf_data"))
        witness = "data"
        agreement = both(*(f"(=> {h} {eq(x,witness)})" for h, x in hits))
        any_hit = "(or " + " ".join(h for h, _ in hits) + ")"
        yield "agree", both(en, any_hit, agreement), eq(out, witness)
        for i in (0, 17, 18, 30, 42, 44):
            h, x = hits[i]
            yield f"unique_{i}", both(en, h), both(*(neg(k) for k, _ in hits if k != h))
            yield f"winner_{i}", both(en, h), eq(out, x)
            # Exact weaker guard: other contributors add no new set bits.
            yield f"subset_{i}", both(en, h, *(f"(=> {k} (= (bvor {x} {y}) {x}))"
                                                    for k, y in hits if k != h)), eq(out, x)
    elif top == "BusyView":
        for j, i in enumerate((0, 1, 63, 127)):
            busy = bit(w("current", 1), j)
            for mask in range(4):
                guard = [w("rst_n"), neg(bit(w("written"), j)), busy]
                if mask & 1:
                    guard.append(neg(bit(w("cancelled"), j)))
                if mask & 2:
                    guard.append(bit(w("cleared"), j))
                yield f"held_{i}_{mask}", both(*guard), bit(w("current"), j)
            yield f"set_{i}", both(w("rst_n"), bit(w("written"), j),
                                   bit(w("cleared"), j)), busy
    elif top == "lp_ldq_ent":
        # Packed lp_ldq_t of b5a3b527. result starts above 35 low field bits.
        def result(t):
            return f"((_ extract 66 35) {w('f_q', t)})"
        def second(t):
            return bit(w("f_q", t), 7)
        def state(code, t=0):
            return eq(w("st_q", t), f"#x{code:x}")
        # lp_l2dec_t.act, LP_L2[0]=1. The selected LDQ decision can
        # differ from an individual port's action on duplicate indices.
        act = f"((_ extract 14 12) {w('l2_dec')})"
        direct = both(w("l2_ok"), eq(act, "#b001"))
        reply = both(w("rs_ok"), w("rs_hit"))
        yield "l2_exclusive", w("l2_ok"), neg(w("rs_ok"))
        yield "l2_overlap", both(w("l2_ok"), w("rs_ok")), eq(act, "#b100")
        yield "direct_exclusive", direct, neg(w("rs_ok"))
        yield "direct_wb3", direct, eq(w("st3"), "#x9")
        yield "reply_wb3", reply, eq(w("st3"), "#x9")
        yield "free_reply_wb3", both(reply, neg(w("rs_busy"))), eq(w("st3"), "#x9")
        yield "busy_reply_wbp", both(reply, w("rs_busy")), w("st3_wbp")
        # Holding a replay register only needs exclusion of RDY. Check
        # the backward cone, including DCW -> RPW -> RDY on a cache miss.
        def outside(t):
            return both(*(neg(state(k, t)) for k in (3, 4, 5)))
        yield "pipe_rdy", state(2), neg(state(5, 1))
        yield "pipe_no_l2", both(state(2), neg(w("l2_ok"))), outside(1)
        yield "rp_closed", both(outside(0), neg(w("l2_ok"))), outside(1)
        yield "rp_without_dcw", both(neg(state(4)), neg(state(5)), neg(w("l2_ok"))), neg(state(5, 1))
        yield "rp_registered", both(outside(0), neg(w("l2_v"))), outside(1)
        yield "rp_enter", w("rp_pick"), both(outside(1), f"(or {state(0,1)} {state(2,1)})")
        quiet = both(neg(w("l2_ok")), neg(w("wb_go")))
        def safe(t):
            return both(outside(t), neg(state(10, t)))
        yield "rp_no_spd", both(safe(0), quiet), safe(1)
        yield "rp_pipe", both(state(2), quiet), safe(1)
        yield "rp_pipe_rdy", both(state(2), neg(w("l2_ok")), state(5, 1)), w("dfr")
        yield "rp_no_write", both(state(2), neg(w("wb_go")), state(5, 1)), w("l2_ok")
        yield "rp_hold", both(state(2), quiet, neg(w("al")), neg(w("mi_pick")),
                              neg(w("empty8"))), f"(or {state(0,1)} {state(2,1)})"
        yield "flush", w("flush"), state(0, 1)
        yield "flush_no_pick", both(w("flush"), neg(w("rp_pick"))), state(0, 1)
        yield "defer_once", second(0), neg(w("dfr"))
        yield "second_hold", both(second(0), neg(w("al"))), second(1)
        pf = bit(w("f_q", 0), 68)
        next_pf = bit(w("f_q", 1), 68)
        yield "pf_history", both(neg(w("al")), neg(next_pf)), both(neg(pf), neg(w("tl_pf")))
        yield "pf_next", "true", eq(next_pf, both(neg(w("al")), f"(or {pf} {w('tl_pf')})"))
        yield "pf_overwrites", both(neg(w("al")), w("tl_pf")), eq(result(1), w("vaddr6"))
        yield "pf_spd", state(10), neg(pf)
        yield "pf_wbp", state(6), neg(pf)
        yield "violation", both(w("dfr"), w("vio_new")), w("sec4v")
        yield "release", w("u_ms.g_on.rel"), w("sec4v")
        yield "spd_result", state(10), eq(w("res_v"), result(0))
        yield "ready_result", state(6), eq(w("res_v"), result(0))
        yield "deferred_rewrite", both(w("dfr"), neg(w("al"))), eq(result(1), w("res_v"))
        for mask in range(4):
            extra = []
            if mask & 1:
                extra.append(neg(w("al")))
            if mask & 2:
                extra.append(neg(w("tl_pf")))
            yield f"direct_{mask}", both(w("dfr"), w("wb_go_d"), *extra), eq(result(1), w("wb_d_data"))
            yield f"queued_{mask}", both(w("dfr"), neg(w("wb_go_d")), w("st3_wbp"), *extra), eq(result(1), w("res_v"))
            yield f"hold_{mask}", both(f"(or {state(10)} {state(6)})", neg(w("wb_go")), *extra), eq(result(1), result(0))
    else:
        for unit, delay, base in (("mul", 1, 4), ("div", 16, 6)):
            for i in range(2):
                final = bit(w("wake_valid", delay), base+i)
                dest = lane(w("wake_preg", delay), base+i, 7, 14)
                def origin(slot):
                    hit = (f"u_mul.g_stage[0].g_slot[{slot}].g_first.hit" if unit == "mul"
                           else f"u_div.g_slot[{slot}].hit")
                    return "(or " + " ".join(both(bit(w(hit), r), bit(w(unit+"_req_valid"), r),
                            eq(dest, lane(w(unit+"_req_preg"), r, 7, 2))) for r in range(2)) + ")"
                yield f"{unit}_{i}_origin", final, origin(i)
                yield f"{unit}_{i}_same_index", final, both(bit(w(unit+"_req_valid"), i),
                         eq(dest, lane(w(unit+"_req_preg"), i, 7, 2)))
                yield f"{unit}_{i}_live", final, both(*(both(w("rst_n", j), neg(w("flush_all", j)))
                                                       for j in range(delay)))
                if unit == "div":
                    for j in range(1, 16):
                        p = f"u_div.g_slot[{i}]."
                        yield f"div_{i}_age_{j}", final, both(w(p+"valid_q", j),
                            eq(w(p+"count_q", j), f"#x{16-j:x}"), eq(w(p+"preg_q", j), dest))


def specialize(smt, top, prefix, depth):
    """Instantiate the existing Yosys definitions once per frame to share subterms."""
    head, trans = smt.split(f"(define-fun |{top}_t| ")
    sort = f"|{top}_s|"
    decl = re.search(r"^\(define-sort .*", head, re.M).group()
    forms = []
    for line in head.splitlines():
        if not line or line.startswith((";", "(define-sort")):
            continue
        lhs, rhs = line.split(f" ((state {sort})) ")
        assert lhs.startswith("(define-fun |")
        forms.append((lhs[len("(define-fun "):], rhs.split(" ;")[0]))
    body = trans.split(" Bool ", 1)[1].split("; end of module")[0]
    body = re.sub(r";[^\n]*", "", body).strip()[:-1]
    output = [decl]
    def instantiate(term, frame):
        term = re.sub(r"\((\|[^|]+\|) (state|next_state)\)",
                      lambda m: m[1][:-1]+f"@{frame+int(m[2]=='next_state')}|", term)
        return re.sub(r"\bstate\b", f"s{frame}", term)
    for i in range(-prefix, depth+1):
        output.append(f"(declare-const s{i} {sort})")
        for name, rhs in forms:
            symbol = f"{name[:-1]}@{i}|"
            # Avoid Z3 recursively expanding large definitions in each query.
            if top in ("lp_ldq_ent", "Direct"):
                sort_rhs, expr = re.fullmatch(r"(Bool|\(_ BitVec \d+\)) (.*)\)", rhs).groups()
                output.append(f"(declare-const {symbol} {sort_rhs})")
                output.append(f"(assert (= {symbol} {instantiate(expr, i)}))")
            else:
                output.append(f"(define-fun {symbol} () "+instantiate(rhs, i))
        if i > -prefix:
            output.append(f"(define-fun step{i-1} () Bool "+instantiate(body, i-1)+")")
            if i > 0:
                output.append(f"(assert step{i-1})")
    return "\n".join(output)


def screen(top):
    smt = (OUT / (top + ".smt2")).read_text()
    widths = dict(re.findall(r"^; yosys-smt2-wire (\S+) (\d+)$", smt, re.M))
    assert all(f"(define-fun |{top}_{k}| ((state |{top}_s|)) Bool true)" in smt for k in "hiu")
    if top == "lp_ldq_ent":
        assert widths["f_q"] == "185"
    def wire(name, t=0):
        assert name in widths, name
        return f"|{top}_n {name}@{t}|"
    depth = {"isu_wake_src": 16, "prf_bypass": 0}.get(top, 1)
    prefix = 2 if top in ("BusyView", "isu_wake_src", "lp_ldq_ent") else int(depth > 0)
    setup = ["(set-logic QF_BV)", specialize(smt, top, prefix, depth),
             "(set-option :timeout 10000)", "(declare-const data (_ BitVec 32))"]
    # Check the implication on arbitrary states first. Then seek a reset trace
    # for failures. No external producer discipline is granted to these cuts.
    reset = both(neg(wire("rst_n", -prefix)), *(f"step{i}"
                 for i in range(-prefix, 0))) if depth else "true"
    rows = []
    for name, guard, claim in candidates(top, wire):
        rows.append((name, guard, claim))
        for q in (guard, both(guard, neg(claim)), both(reset, guard), both(reset, guard, neg(claim))):
            setup.append(f"(push 1)\n(assert {q})\n(check-sat)\n(pop 1)")
    query = OUT / (top + ".queries.smt2")
    query.write_text("\n".join(setup)+"\n")
    answer = subprocess.run(["z3", str(query)], text=True, stdout=subprocess.PIPE, timeout=240)
    (OUT / (top + ".answers")).write_text(answer.stdout)
    vals = answer.stdout.splitlines()
    if answer.returncode or len(vals) != len(rows)*4 or set(vals)-{"sat", "unsat", "unknown"}:
        raise RuntimeError(top+" "+answer.stdout[:300])
    results = []
    for n, (name, guard, claim) in enumerate(rows):
        possible, step, cover, bad = vals[n*4:n*4+4]
        assert not (step == "unsat" and bad == "sat")
        status = ("reject" if bad == "sat" else "candidate" if step == "unsat" and cover == "sat"
                  else "vacuous" if possible=="unsat" else "open")
        if "unknown" in (possible, step, cover, bad):
            status = "open"
        results.append(dict(unit=top, name=name, prefix=prefix, depth=depth, latency=1 if name.startswith("mul_") else depth, possible=possible, status=status,
                            step=step, reset_cover=cover, reset_failure=bad, guard=guard, claim=claim))
    # Save one reproducible input/state trace per rejected implication.
    cases = [r for r in results if r["status"] == "reject"]
    if cases:
        signals = re.findall(r"^; yosys-smt2-(?:input|register|output) (\S+) \d+$", smt, re.M)
        values = " ".join(wire(x, i) for i in range(-prefix, depth+1) for x in dict.fromkeys(signals))
        replay = setup[:4]
        for row in cases:
            replay += [f'(echo "{row["name"]}")', "(push 1)",
                       "(assert "+both(reset, row["guard"], neg(row["claim"]))+")",
                       "(check-sat)", f"(get-value ({values}))", "(pop 1)"]
        tests = OUT / (top + ".witness.smt2")
        tests.write_text("\n".join(replay)+"\n")
        trace = subprocess.check_output(["z3", str(tests)], text=True, timeout=120)
        if trace.splitlines().count("sat") != len(cases):
            raise RuntimeError(top+" witness count")
        (OUT / (top+".traces")).write_text(trace)
    print(top, len(rows), "screened", sum(r["status"]=="candidate" for r in results), "candidates", flush=True)
    return results


def mine_ldq():
    """Houdini over state/field predicates, starting after the reset edge."""
    top = "lp_ldq_ent"
    smt = (OUT / (top + ".smt2")).read_text()
    bound = 4
    setup = ["(set-logic QF_BV)", specialize(smt, top, 1, bound),
             "(set-option :timeout 10000)"]
    # After one reset edge only the control state is guaranteed reset.
    reset = both("step-1", neg(f"|{top}_n rst_n@-1|"))
    fields = {"second": 7, "vio": 8, "spec": 9, "lrsc": 67, "pf": 68, "mmio": 69}
    states = "EMPTY ALLOC PIPE DCW RPW RDY WBP MMW MMR WB3 SPD".split()
    def state(t):
        return f"|{top}_n st_q@{t}|"
    def gen():
        yield "legal", ["true"]*(bound+1), [f"(bvule {state(t)} #xa)" for t in range(bound+1)]
        for code, label in enumerate(states):
            guards = [eq(state(t), f"#x{code:x}") for t in range(bound+1)]
            for field, offset in fields.items():
                for sense in (0, 1):
                    atoms = [bit(f"|{top}_n f_q@{t}|", offset) for t in range(bound+1)]
                    yield f"{label}.{field}={sense}", guards, [
                        f"(=> {g} {a if sense else neg(a)})" for g, a in zip(guards, atoms)]
    pool = {key: (guards, props) for key, guards, props in gen()}
    commands = []
    def check(solver, q):
        cmd = f"(push 1)\n(assert {q})\n(check-sat)\n(pop 1)\n"
        commands.append(cmd)
        solver.stdin.write(cmd)
        solver.stdin.flush()
        result = solver.stdout.readline().strip()
        if result not in ("sat", "unsat"):
            raise RuntimeError("LDQ solver returned "+result)
        return result == "sat"
    removed = {}
    covered = set()
    with subprocess.Popen(["z3", "-in"], text=True, stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as solver:
        solver.stdin.write("\n".join(setup)+"\n")
        # Base case is included in the disjunction of bad frames at 0..bound.
        for key, (guards, props) in list(pool.items()):
            if check(solver, both(reset, neg(both(*props)))):
                removed[key] = "bounded counterexample"
                del pool[key]
            elif check(solver, both(reset, "(or "+" ".join(guards)+")")):
                covered.add(key)
        rounds = 0
        while pool:
            rounds += 1
            # No reset or other environment constraint in this step. Recheck
            # every survivor after dropping any non-inductive conjunct.
            inv = both(*(p[0] for g, p in pool.values()))
            failed = [k for k, (_, p) in pool.items() if check(solver, both(inv, neg(p[1])))]
            if not failed:
                break
            for key in failed:
                removed[key] = f"induction round {rounds}"
                del pool[key]
        solver.stdin.close()
        if solver.wait(timeout=10):
            raise RuntimeError("LDQ solver failed")
    (OUT / "induction.smt2").write_text("\n".join(setup)+"\n"+"".join(commands))
    mined = sorted(pool)
    print("LDQ inductive set", mined, flush=True)
    return dict(bound=bound, rounds=rounds, kept=mined, no_cover=sorted(set(pool)-covered),
                removed=removed, queries=len(commands))


def cross_check(kept):
    # Borrow the unmodified port declarations. Monitor the real instance.
    if not kept:
        raise RuntimeError("No LDQ invariants")
    src = (RTL / "backend/lsu/lp_ldq_ent.sv").read_text()
    header = src.split("module lp_ldq_ent", 1)[1].split("\n);", 1)[0]
    clauses = []
    for name in kept:
        if name == "legal":
            clauses.append("(dut.st_q <= LS_SPD)")
        else:
            state, pair = name.split(".")
            field, value = pair.split("=")
            clauses.append(f"(dut.st_q != LS_{state} || q_o.{field} == 1'b{value})")
    wrapper = ("module LdqView"+header+",\n  output logic invariant\n);\n"
               "  lp_ldq_ent #(.IDX(IDX)) dut (.*);\n"
               "  assign invariant = "+" &&\n    ".join(clauses)+";\nendmodule\n")
    (OUT/"LdqView.sv").write_text(wrapper)

    def verify(i):
        log = OUT / f"ldq_{i}.log"
        with log.open("w") as f:
            subprocess.run([sys.executable, __file__, "--export", "lp_ldq_ent", str(i)],
                           stdout=f, stderr=subprocess.STDOUT, check=True, timeout=90)
        if log.read_text().count("no model found: SUCCESS!") != 2:
            raise RuntimeError(str(log))
    with ThreadPoolExecutor(8) as pool:
        list(pool.map(verify, range(64)))
    print("LDQ base + step passed on all 64 entries", flush=True)


def main():
    OUT.mkdir(exist_ok=True)
    lock = (OUT / ".lock").open("a")
    fcntl.flock(lock, fcntl.LOCK_EX)
    subprocess.run(["bash", "scripts/huma_rv32.sh"], check=True)
    with ThreadPoolExecutor(len(UNITS)) as pool:
        list(pool.map(generate, UNITS))
        mined = pool.submit(mine_ldq)
        results = sum(pool.map(screen, UNITS), [])
    info = dict(z3=subprocess.check_output(["z3", "--version"], text=True).strip(),
                hashes={u: hashlib.sha256((OUT/(u+".smt2")).read_bytes()).hexdigest() for u in UNITS},
                results=results, induction=mined.result())
    cross_check(info["induction"]["kept"])
    info["induction"]["sat_entries"] = 64
    report = OUT / "screen.tmp"
    report.write_text(json.dumps(info, indent=2)+"\n")
    report.replace(OUT / "screen.json")
    totals = {k: sum(r["status"] == k for r in results)
              for k in ("candidate", "reject", "vacuous", "open")}
    print(totals)
    if any(r["status"]=="open" for r in results):
        sys.exit("Open candidates require inspection")


if __name__ == "__main__":
    main()
