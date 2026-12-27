#!/usr/bin/env python3
"""Prove the control conditions for a stalled fill, and check a long stall from reset."""
from pathlib import Path
import subprocess
from huma_smt_comb import yosys

subprocess.run(["bash", "scripts/huma_rv32.sh"], check=True)
rtl = Path("build/rv32/rtl")
dc = rtl/"memsys/dcache"
out = Path("build/huma-fill-sat")
out.mkdir(parents=True, exist_ok=True)
src = out/"Fill.sv"
src.write_text("""module Fill import dcache_pkg::*; (
 input logic clk, rst_n, accept, response, fr_valid,
 input logic [LINE_W-1:0] fr_line,
 input logic [WAYS-1:0] fs_valid, fs_dirty,
 input logic [2:0] fs_plru,
 output logic [CNT_W-1:0] free,
 output logic full, stalled, fill, holds, bounded, released, schedule);
 logic valid, push;
 logic [LINE_W-1:0] line;
 logic [MSHR_IDW-1:0] ticket;
 logic [LINE_BITS-1:0] bytes;
 logic dirty, same_fill;
 dcache_s1 s1(.clk,.rst_n,.fr_valid,.fr_line,.fr_id('0),.fr_dirty('0),.fr_pf('0),.fr_data('0),
   .s2_fill_valid(fill),.s2f_valid(valid),.s2f_id(ticket),.s2f_line(line),.s2f_data(bytes),
   .s2f_dirty(dirty),.same_fill,.mrg_en('0),.mrg_word('{default:0}),.mrg_data('{default:0}),
   .mrg_strb('{default:0}),.mrg_l2('{default:'0}),.blocked('0),.ld_req_valid('0),
   .ld_req_addr('{default:0}),.ld_req_id('{default:0}),.ld_req_replay('{default:0}),
   .st_req_valid('0),.st_req_addr('{default:0}),.st_req_id('{default:0}),.st_req_data('{default:0}),
   .st_req_strb('{default:0}),.st_req_l2('{default:'0}),.icache_req(3'd4),
   .pf_head_valid('0),.pf_head_line('0),.pf_head_llc('0));
 logic [LINE_W-1:0] evict_line;
 logic [LINE_BITS-1:0] evict_data;
 dcache_s2_fill s2(.s2f_valid(valid),.s2f_line(line),.s2f_id(ticket),.s2f_dirty(dirty),.s2f_data(bytes),
   .fs_valid,.fs_dirty,.fs_plru,.fs_tag('{default:0}),.fs_line('{default:0}),
   .wb_has_room(|free),.fill_valid(fill),.evict_valid(push),.evict_line,.evict_data);
 dcache_wb fifo(.clk,.rst_n,.ax_req_accepted(accept),.ax_resp_valid(response),.free,
   .byp_en('0),.byp_line('{default:0}),.byp_word('{default:0}),.mrg_en('0),
   .mrg_line('{default:0}),.mrg_word('{default:0}),.mrg_data('{default:0}),
   .mrg_strb('{default:0}),.mrg_l2('{default:'0}),
   .push_valid(push),.push_line(evict_line),.push_data(evict_data));
 assign full=fifo.count_q==WB_N;
 assign bounded=fifo.count_q<=WB_N;
 assign stalled=s1.fill_hold;
 assign holds=!stalled || (full && !response && s2.victim_dirty && s1.fill_occupies_bank);
 assign released=!(same_fill && response) || (fill && !s1.fill_occupies_bank);
 logic [4:0] tick;
 always_ff @(posedge clk) if(!rst_n) tick<=2; else tick<=tick+1;
 assign schedule=tick==22 ? full && !fill && s1.fill_occupies_bank :
                 tick>=23 && tick<30 ? stalled :
                 tick==30 ? fill && !s1.fill_occupies_bank : 1'b1;
endmodule
""")
files = [rtl/"common/ttg_cfg_pkg.sv",rtl/"common/ttg_first_set.sv"]
files += [dc/(n+".sv") for n in "dcache_pkg dcache_s1 dcache_s2_fill dcache_wb_find dcache_wb".split()]
d = yosys.Design()
for cmd in ("read_slang -DSYNTHESIS --top Fill "+" ".join(map(str,files+[src])),
            "prep -flatten -top Fill", "memory_map", "opt -full", "check -assert",
            "sat -seq 2 -set-at 1 rst_n 0 -prove-skip 1 -prove bounded 1 -verify",
            "sat -seq 2 -set-at 1 bounded 1 -prove-skip 1 -prove bounded 1 -prove holds 1 -prove released 1 -verify"):
    yosys.run_pass(cmd,d)
stimulus=("sat -seq 30 -set rst_n 1 -set-at 1 rst_n 0 -set fs_valid 15 -set fs_dirty 15 "
          "-set accept 0 -set-at 4 accept 1 -set response 0 -set-at 30 response 1 "
          "-set fr_valid 0 -set fr_line 26'h2000000 ")
for t in range(2,18):
    stimulus+=f"-set-at {t} fr_valid 1 -set-at {t} fr_line {0x2000001+(t-2)//2} "
for t in range(22,31):
    stimulus+=f"-set-at {t} fr_valid 1 "
yosys.run_pass(stimulus+"-prove-skip 1 -prove schedule 1 -verify -timeout 60",d)
yosys.run_pass(stimulus+"-prove-skip 29 -prove fill 0 -falsify -show free,full,stalled,fill,fr_valid,response -timeout 60",d)
