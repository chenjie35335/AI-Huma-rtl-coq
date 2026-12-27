#!/usr/bin/env python3
"""LDQ row 5 and DCache S1. S2 and the response latch with synthetic cache RAM."""
from pathlib import Path
import subprocess
import re
import argparse
parser = argparse.ArgumentParser(description=__doc__)
mode = parser.add_mutually_exclusive_group()
mode.add_argument("--residency", action="store_true", help="check the eight-cycle retry interval only")
mode.add_argument("--equal-byte", action="store_true", help="exercise two distinct words yielding identical LBU data")
args = parser.parse_args()
residency = args.residency
from huma_smt_comb import yosys

subprocess.run(["bash", "scripts/huma_rv32.sh"], check=True)
rtl = Path("build/rv32/rtl")
lsu = rtl / "backend/lsu"
dc = rtl / "memsys/dcache"
out = Path("build/huma-epoch-residency" if residency else "build/huma-epoch-sat")
if args.equal_byte:
    out = Path("build/huma-epoch-equal-byte")
out.mkdir(parents=True, exist_ok=True)
src = out / "Epoch.sv"
def header(p):
    return p.read_text().split("module "+p.stem, 1)[1].split("\n);", 1)[0]

# Use lp_pkg's NLD and NST consistently. S1 exposes separate store types.
a = header(lsu/"lp_ldq_ent.sv").split(") (",1)[1]
b = header(dc/"dcache_s1.sv").split("input  logic [NLD-1:0]",1)[1]
b = "input logic [NLD-1:0]"+b
for name in "st2_t NSLOT LINE_W MSHR_IDW LINE_BITS WORD_W DW SBW".split():
    b = re.sub(r"\b"+name+r"\b","dcache_pkg::"+name,b)
src.write_text("module Epoch import ttg_cfg_pkg::*; import lp_pkg::*; ("+a+",\n"+b+"""
,
 output logic [31:0] word0,word2,wb0,wb2,
 output logic [NLD-1:0] wb, done, writes,
 output logic [PRFW-1:0] dest0, dest2,
 output logic different, selected_pair, bad_order,
 output logic [31:0] chosen, chosen_wb,
 output logic equal_pair, waiting0, eight, nine, pulse_ok, bad_step, bad_drop, alias_epoch, ok, stale, example, invalid, launch, allocated,
 output logic [3:0] epoch, current, selected, take, grant5,
 output logic [3:0] state,
 output logic [9:0] slot0,slot1,slot2);
 assign slot0=slot_id[0][9:0];
 assign slot1=slot_id[1][9:0];
 assign slot2=slot_id[2][9:0];
 logic [NLD-1:0] raw, retry, published, lsu_src;
 logic [dcache_pkg::NSLOT-1:0] pending;
 logic [31:0] raw_data[NLD], data[NLD], packet[NLD], addr[NLD], req[NLD];
 logic [1:0] raw_cmd[NLD], replay[NLD];
 logic [dcache_pkg::WAYS-1:0] ways[NLD], pf[NLD];
 logic [dcache_pkg::TAG_W-1:0] tags[NLD][dcache_pkg::WAYS];
 logic [31:0] words[NLD][dcache_pkg::WAYS];
 for(genvar i=0;i<NLD;i++) begin
   assign lsu_src[i]=!slot_id[i][31];
   assign req[i]=slot_id[i];
   assign addr[i]=slot_addr[i];
   assign ways[i]=1;
   assign pf[i]=0;
   for(genvar j=0;j<dcache_pkg::WAYS;j++) begin
     assign tags[i][j]=addr[i][31 -: dcache_pkg::TAG_W];
     assign words[i][j]=addr[i] & 32'hfffffffc;
   end
 end
 dcache_s2_ld loads(.slot_valid(slot_valid[NLD-1:0]), .slot_replayed(slot_replayed[NLD-1:0]),
   .slot_pf, .slot_perf_replay, .slot_lsu(lsu_src), .rd_pf(pf), .s2f_valid, .s2f_line,
   .fr_valid, .fr_line, .slot_addr(addr), .retry_issue(retry_issue[NLD-1:0]),
   .icache_req_s2, .rd_valid(ways), .rd_tag(tags), .rd_data(words),
   .byp_valid('0), .byp_data(addr), .find_hit('0), .free_in('0),
   .resp_valid(raw), .resp_data(raw_data), .resp_retry(retry), .resp_replay(raw_cmd),
   .mreq_en(), .lu_en(), .lu_way(), .alloc_cnt(), .byp_and_hit(), .pf_cand(),
   .acc_valid(), .acc_line(), .acc_miss(), .acc_pf_hit(), .pfc_en());
 dcache_resp publish(.clk, .rst_n, .phase0(1'b1), .ld_valid(raw), .ld_data(raw_data),
   .ld_id(req), .ld_retry(retry), .ld_replay(raw_cmd), .st_valid('0),
   .st_replay('{default:0}), .st_id(st_req_id), .fill_valid(s2_fill_valid), .rel_event(1'b0),
   .fill_line(s2f_line), .slot_addr, .slot_data, .slot_strb, .slot_l2, .fr_valid, .fr_line,
   .fr_dirty, .fr_data, .frf_dirty(), .frf_data(), .pend_valid(pending),
   .pub_ld_valid(published), .pub_ld_data(data), .pub_ld_id(packet), .pub_ld_retry(),
   .pub_ld_replay(replay), .pub_st_valid(), .pub_st_replay(), .pub_st_id(), .pub_fill(), .pub_fill_line());
 assign word0=data[0];
 assign word2=data[2];
 // lp_core response branch restricted to row 5 and no simultaneous L2_WBD.
 logic [NLD-1:0] direct;
 logic [LQW-1:0] indices[NLD], result_idx[NLD];
 logic [31:0] result[NLD], value[NLD];
 for(genvar i=0;i<NLD;i++) begin
   assign direct[i]=grant5[i] && rs_ok && replay[i]==0;
   assign indices[i]=packet[i][LQW-1:0];
   assign value[i]=lsu_pkg::extract_data(data[i],q_o.paddr[lsu_pkg::OW-1:0],q_o.func3);
 end
 lp_l3 stage(.clk,.rst_n,.wbd_v(direct),.wbd_idx(indices),.wbd_hasdata('1),.wbd_data(value),
   .wb3_r({LQ{wb3_r}}),.wbw_v(wb),.wbw_idx(result_idx),.wbw_hd(),.wbw_data(result));
 lp_ldq_t rows[LQ];
 for(genvar n=0;n<LQ;n++) assign rows[n]=n==5 ? q_o : '0;
 logic [LQ-1:0] free_rows, free_direct;
 logic [31:0] payload[NLD];
 logic [PRFW-1:0] dest[NLD];
 logic [ROBW-1:0] rob[NLD];
 lp_wb commit_ports(.wbd_v(wb), .wbd_idx(result_idx), .wbd_hasdata('1), .wbd_data(result),
   .ldq_q(rows), .ldq_res('{default:0}), .wbp_vec('0), .sq('{default:'0}), .alive_w('0),
   .head_q('0), .rsv_valid(1'b0), .rsv_addr('0), .wb_go(free_rows), .wb_go_d(free_direct),
   .wb_go_s(), .sc_go(), .wb_valid(done), .wb_diag(), .wb_result(payload), .wb_dest(dest),
   .wb_br(), .wb_rob(rob), .wb_dest_en(writes), .wb_pf_load(), .wb_pf_store(), .wb_defer(),
   .wb_flushp(), .wb_isw(), .sta_valid(), .sta_vaddr(), .sta_br(), .sta_rob(), .sta_pf(),
   .lr1_v(), .lr1_addr(), .lr1_br(), .sc_clr(), .lr2_v(), .lr2_addr(), .lr2_br());
 assign dest0=dest[0];
 assign dest2=dest[2];
 assign wb0=payload[0];
 assign wb2=payload[2];
 logic dual;
 assign dual=done[0] && done[2] && writes[0] && writes[2] && dest0==dest2 &&
                  dest0!=0 && rob[0]==rob[2] && wb[0] && wb[2] && result_idx[0]==5 && result_idx[2]==5;
 assign different=dual && wb0!=wb2;
 assign equal_pair=dual && wb0==wb2 && wb0==chosen_wb;
 logic hit;
 logic [NLD-1:0] last_port;
 always_ff @(posedge clk) chosen_wb<=lsu_pkg::extract_data(chosen,q_o.paddr[lsu_pkg::OW-1:0],q_o.func3);
 assign selected_pair=different && wb2==chosen_wb && wb0!=chosen_wb;
 assign waiting0=retry_busy[0] || retry_issue[0];
 logic [8:0] history;
 always_ff @(posedge clk) history<=rst_n ? {history[7:0],waiting0} : 9'b0;
 // At WB the prior cycle is the response, two cycles back is the new request.
 assign eight=&history[8:1];
 assign nine=eight && history[0];
 dcache_s1 cache(.*, .blocked(pending));
 lp_l2dec_t cmd;
 always_comb begin
   cmd='0;
   cmd.act=L2_DCW;
 end
 logic active;
 always_ff @(posedge clk) begin
   active<=rst_n && launch;
   epoch<=epoch_nx;
 end
 lp_ldq_ent #(.IDX(5)) row(.*, .wb_go(free_rows[5]), .wb_go_d(free_direct[5]), .l1_launch(take), .l1_tgt(take),
   .l2_v(active), .l2_ep(epoch), .l2_dec(cmd),
   .rs_raw(chosen), .rs_v(|grant5), .rs_ep(selected), .rs_hit(hit), .rs_rep(2'b0));
 assign current=q_o.epoch;
 assign state=row.st_q;
 assign allocated=row.al;
 assign launch=|take;
 assign pulse_ok=(!launch || !dead_r) && !(allocated && launch);
 // A registered PIPE row cannot be freed by another row's WB.
 assign bad_drop=state==LS_PIPE && !row.kill && row.st_d==LS_EMPTY;
 assign bad_step=epoch_nx!=current+4'(allocated)+4'(launch && !dead_r);
 logic [3:0] first_epoch;
 logic seen;
 always_ff @(posedge clk) begin
   seen<=seen || launch;
   if(!seen && launch) first_epoch<=epoch_nx;
 end
 assign alias_epoch=seen && launch && first_epoch==epoch_nx;
 always_comb begin
   ok=1;
   selected=0; hit=0; chosen=0; last_port='0;
   for(int i=0;i<NLD;i++) begin
     take[i]=ld_req_valid[i] && ld_req_id[i][5:0]==5;
     if(ld_req_valid[i] && (i==3 || retry_busy[i] || |ld_req_id[i][31:10])) ok=0;
     if(take[i] && (ag[i].func3!=2 || ag[i].lr || ag[i].dest!=7 || tl[i].pf || !tl_tgt[i] || !tl[i].hit ||
                       tl[i].paddr!=ld_req_addr[i] || tl_tgt!=take)) ok=0;
     if(take[i] && ld_req_id[i][9:6]!=epoch_nx) ok=0;
     for(int j=0;j<i;j++)
       if(ld_req_valid[i] && ld_req_valid[j] && ld_req_id[i][5:0]==ld_req_id[j][5:0]) ok=0;
     grant5[i]=published[i] && !packet[i][31] && packet[i][5:0]==5;
     if(grant5[i]) begin chosen=data[i]; last_port='0; last_port[i]=1; selected=packet[i][9:6]; hit=(replay[i]==0); end
   end
   if (allocated && !empty_w) ok=0;
   if ((|ag_acc) && state!=LS_ALLOC) ok=0;
   if (take!=ag_acc || (launch && (!pipe8 || dead_r))) ok=0;
   if (!rst_n && (|ld_req_valid || allocated || launch)) ok=0;
   // Check selected response with an independent descending-priority mask.
   bad_order=0;
   for(int i=0;i<NLD;i++) begin
     if(last_port[i] != (grant5[i] && !(|(grant5>>(i+1))))) bad_order=1;
     if(last_port[i] && rs_ok && (chosen!=data[i] || current!=packet[i][9:6])) bad_order=1;
   end
   stale=0;
   for(int i=0;i<NLD;i++) begin
     if(grant5[i] && packet[i][9:6]!=current && rs_ok && hit && replay[i]==0) stale=1;
   end
   example=done[2] && writes[2] && dest2==7 && wb2==32'h80000040;
   invalid=rs_ok && (current!=selected || !(|grant5));
 end
endmodule
""")
if args.equal_byte:
    src.write_text(src.read_text().replace("ag[i].func3!=2", "ag[i].func3!=4"))
files = [rtl/"common/ttg_cfg_pkg.sv",dc/"dcache_pkg.sv",dc/"dcache_s1.sv",
         rtl/"common/ttg_onehot_to_idx.sv",rtl/"common/ttg_first_set.sv",dc/"dcache_s2_ld.sv",dc/"dcache_resp.sv"]
files += [lsu/(n+".sv") for n in "lsu_pkg lp_pkg lp_ovl lp_wk lp_ent_ms lp_ldq_ent lp_l3 lp_ffs lp_pickn lp_wb".split()]
d=yosys.Design()
for cmd in ("read_slang -DSYNTHESIS --top Epoch "+" ".join(map(str,files+[src])),
            "hierarchy -top Epoch", "flatten", "memory_map", "opt -full", "check -assert",
            "sat -seq 1 -prove invalid 0 -verify -timeout 45"):
    yosys.run_pass(cmd,d)
if not residency and not args.equal_byte:
    # All initial row contents are free. Bound repeated launches by pulse count.
    yosys.run_pass("sat -seq 1 -prove bad_order 0 -verify",d)
    yosys.run_pass("sat -seq 1 -prove bad_drop 0 -verify",d)
    yosys.run_pass("sat -seq 1 -prove bad_step 0 -verify",d)
    for depth, verdict in [(16,"verify"),(17,"falsify")]:
        yosys.run_pass(f"sat -seq {depth} -set rst_n 1 -set pulse_ok 1 -set-at 1 seen 0 "
                       f"-set-at 1 launch 1 -prove alias_epoch 0 -{verdict} "
                       "-show launch,allocated,current,epoch_nx,alias_epoch -timeout 90",d)
# Cycle numbers are one-based. The PL12 event follows its request by one cycle.
# Allocation 2, request 5, flush 6, allocation 11, request 13, PL12 14, WB 15.
base=("sat -seq 15 -set-at 1 rst_n 0 -set rst_n 1 -set ok 1 -set icache_req 4 "
      "-set pf_head_valid 0 -set mm_go 0 -set mi_pick 0 -set mispred 0 -set rp_pick 0 "
      "-set rs_busy 0 -set-at 6 flush 1 -set flush 0 -prove-skip 14 "
      "-set allocated 0 -set-at 2 allocated 1 -set-at 11 allocated 1 "
      "-show flush,rst_n,allocated,launch,state,take,grant5,epoch,current,selected,rs_ok,stale,slot0,slot1,slot2,wb,done,writes,dest0,dest2,wb0,wb2,word0,word2,chosen,chosen_wb,ld_req_addr,ld_req_valid,fr_valid,fr_line,s2_fill_valid -timeout 150 ")
requests=("-set-at 2 current 0 -set ld_req_valid 0 -set-at 5 ld_req_valid 1 -set-at 13 ld_req_valid 4 "
          "-set take 0 -set-at 5 take 1 -set-at 13 take 4 "
          "-set-at 5 ld_req_addr 128'h80000400000000000000000000000000 "
          "-set-at 13 ld_req_addr 128'h00000000000000008000004000000000 ")
idle="-set fr_valid 0 -set s2_fill_valid 0 "
def fill_until(end):
    return ("-set fr_line 26'h2000000 -set fr_valid 0 -set s2_fill_valid 0 "
            f"-set-at {end} s2_fill_valid 1 "+
            "".join(f"-set-at {t} fr_valid 1 " for t in range(5,end+1)))

if args.equal_byte:
    byte_requests = requests.replace("80000040", "80000100")
    run = base + byte_requests + fill_until(13)
    yosys.run_pass(run+"-prove different 0 -verify", d)
    yosys.run_pass(run+"-set-at 14 stale 1 -set-at 14 word0 32'h80000400 "
                    "-set-at 14 word2 32'h80000100 -prove equal_pair 0 -falsify", d)
    raise SystemExit(0)
if residency:
    show = base.replace("-show flush", "-show waiting0,eight,nine,flush")
    # Unrestricted fill traffic for the necessity test. The cover uses a
    # concrete fill sequence so that an impossible double return cannot pass.
    yosys.run_pass(show+requests+"-set-at 15 eight 0 -prove different 0 -verify",d)
    yosys.run_pass(show+requests+fill_until(13)+"-set-at 15 nine 0 -set-at 15 eight 1 "
                   "-prove selected_pair 0 -falsify",d)
    raise SystemExit(0)
# Leave fill timing free. Even then, the fixed two-launch scenario needs a
# stale hit at the response edge in order to produce unequal writes.
yosys.run_pass(base+requests+"-set-at 14 stale 0 -prove different 0 -verify",d)
yosys.run_pass(base+requests+fill_until(13)+"-prove selected_pair 0 -falsify",d)
for end in (12,11):
    yosys.run_pass(base+requests+fill_until(end)+"-prove different 0 -verify",d)
yosys.run_pass(base+requests+idle+"-prove different 0 -verify",d)
yosys.run_pass(base+requests+idle+"-prove example 0 -falsify",d)
