#!/usr/bin/env python3
"""Check necessary epoch timing and test isolated load-port retry starvation."""
from pathlib import Path
import subprocess
from huma_smt_comb import yosys


def timing(count, start):
    length = 3 * count
    bits = [f"b{i}" for i in range(length)]
    total = "(+ " + " ".join(bits) + ")"
    windows = " ".join("(>= (+ " + " ".join(bits[i:i+3]) + ") 1)"
                       for i in range(length-2))
    base = "(set-logic QF_LIA)\n"
    for v in bits + ["k", "r", "p"]:
        base += f"(declare-const {v} Int)\n"
    for v in bits:
        base += f"(assert (and (>= {v} 0) (<= {v} 1)))\n"
    base += f"(assert (and (>= k {start}) (>= r (+ k {length+1})) (> p r)))\n"
    first = start + length + 2
    for test, result in [
        (f"(< p {first})", "unsat"),
        (f"(and {windows} (< {total} {count}))", "unsat"),
        (f"(and {windows} (= {total} {count}) (= p {first}))", "sat"),
        (f"(and (= {total} {count}) (not (and {windows})))", "sat"),
    ]:
        answer = subprocess.check_output(["z3", "-in"], text=True, timeout=20,
                                         input=base + f"(assert {test})\n(check-sat)\n")
        if answer.strip() != result:
            raise RuntimeError((test, answer))
    print(f"Z3 abstract p>={first}, at least {count} events in {length} transitions", flush=True)


timing(13, 48)
timing(14, 8)
subprocess.run(["bash", "scripts/huma_rv32.sh"], check=True)
out = Path("build/huma-epoch-service")
out.mkdir(parents=True, exist_ok=True)
src = out / "Service.sv"
# Keep all unconstrained inputs unrelated to port 0 free. Fixed line 0
# conflicts with address 0x80000000. This does not constrain the full MSHR.
src.write_text("""module Service import dcache_pkg::*; (
  input logic clk, rst_n, launch, fill, output logic pending);
  logic [31:0] addr[NLD], id[NLD];
  logic [NSLOT-1:0] issue, busy;
  assign addr[0]=32'h80000000;
  assign id[0]=32'h5;
  assign pending=issue[0] || busy[0];
  dcache_s1 dut(.clk, .rst_n, .ld_req_valid(NLD'(launch)), .ld_req_addr(addr),
    .ld_req_id(id), .blocked('0), .pf_head_valid(1'b0), .st_req_valid('0),
    .fr_valid(fill), .fr_line('0), .s2_fill_valid(1'b0),
    .retry_issue(issue), .retry_busy(busy));
endmodule
""")
rtl = Path("build/rv32/rtl")
dc = rtl / "memsys/dcache"
files = [rtl/"common/ttg_cfg_pkg.sv", dc/"dcache_pkg.sv", dc/"dcache_s1.sv", src]
design = yosys.Design()
for cmd in ("read_slang -DSYNTHESIS --top Service "+" ".join(map(str, files)),
            "hierarchy -top Service", "flatten", "memory_map", "opt -full"):
    yosys.run_pass(cmd, design)
base = ("sat -seq 45 -timeout 45 -set rst_n 1 -set-at 1 rst_n 0 "
        "-set launch 0 -set-at 2 launch 1 -set fill 1 ")
# Reset at 1, issue at 2, inspect 43 registered states at 3..45.
yosys.run_pass(base+"-prove-skip 2 -prove pending 1 -verify", design)
yosys.run_pass(base+"-set-at 44 fill 0 -prove-skip 44 -prove pending 0 -verify", design)
print("S1 port 0 holds 43 cycles with continuous fill, clears after one gap")
