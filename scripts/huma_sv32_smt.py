#!/usr/bin/env python3
"""Check Sv32 fetch and Load/Store permissions and addresses against RiscvTrans."""
from pathlib import Path
import subprocess
from huma_smt_comb import check, connect, wire

out = Path("build/huma-sv32-smt")
out.mkdir(parents=True, exist_ok=True)
pins = dict(io_valid="1'b1", io_now_pc="pc", io_now_privilege_mode="priv",
            io_now_privilege_csr_mstatus="status", io_now_privilege_csr_satp="satp",
            io_fetch_0_data="inst[15:0]", io_fetch_1_data="inst[31:16]",
            io_now_privilege_csr_mtvec="mtvec", io_now_privilege_csr_stvec="stvec",
            io_now_privilege_csr_medeleg="deleg", io_now_reg_1="rs1", io_now_reg_2="data", io_mem_read_data="data", io_now_reg_3="old")
for i, name in zip((1, 2, 4, 5), ("dr", "dl", "ir", "il")):
    pins[f"io_tlb_Anotherread_{i}_data"] = name
wiring = connect(pins)
src = out / "Direct.sv"
subprocess.run(["bash", "scripts/huma_rv32.sh"], check=True)
rtl = Path("build/rv32/rtl")
dut = " ".join(str(rtl / n) for n in (
    "common/ttg_cfg_pkg.sv", "memsys/memcpu_pkg/memcpu_pkg.sv",
    "backend/lsu/lsu_pkg.sv", "backend/tlb_mmu/tlb_mmu_pkg.sv", "memsys/ptw_walk/ptw_walk_pte.sv"))
src.write_text("""module WalkPair import tlb_mmu_pkg::*; (
 input logic [31:0] root, sub, va, status,
 input logic [1:0] priv, access_type,
 output logic ok, extra, reserved, output logic [31:0] pa);
 wire [1:0] eff=effective_priv(access_type,priv,status[17],status[12:11]);
 wire down, topLeaf, bottomLeaf;
 wire [19:0] topPPN, bottomPPN;
 wire [7:0] topPerm, bottomPerm;
 ptw_walk_pte topLevel(.level(1'b1),.pte(root),.leaf(topLeaf),.pointer(down),.ppn(topPPN),.perm(topPerm));
 ptw_walk_pte bottomLevel(.level(1'b0),.pte(sub),.leaf(bottomLeaf),.ppn(bottomPPN),.perm(bottomPerm));
 assign ok=eff==3 || ((down ? bottomLeaf : topLeaf) &&
   perm_ok(down ? bottomPerm : topPerm,access_type,eff,status[18],status[19]));
 assign pa=eff==3 ? va : compose_paddr(va[21:0],!down,down ? bottomPPN : topPPN);
 assign reserved=eff!=3 && down && (root[4] || root[6] || root[7]);
 assign extra=ok && (reserved || (eff!=3 && (|root[31:30] || (down && |sub[31:30]))));
endmodule
module Direct(input logic [11:0] imm, input logic ld, uns, input logic [31:0] old, input logic [31:0] satp, status, dr, dl, ir, il, data, deleg, mtvec, stvec,
 input logic [29:0] pc_hi, input logic [31:0] va, input logic [1:0] priv, size,
 output logic wrapLoad, wrapStore, badRealign, badExtract, badGpr, mxrRead, noDirty, loadDenied, signByte, zeroHalf, badTrap, badNext, badStatus, badMode, vecS, vecM, badDest, badEpc, badCause, badTval, toSupervisor, fromMachine, fetchFirst, alignFirst, faultPage, badWrite, badFetch, badData, badWalkI, badWalkD, badClass, badPA, badEnable,
              iPointer, dPointer, iHigh, dHigh,
              largePage, smallPage, mixed, fetchDenied, storeDenied, sumStore);
 wire [31:0] pc={pc_hi,2'b00};
 wire aligned=size==0 || (size==1 && !va[0]) || (size==2 && va[1:0]==0);
 // Reverse the signed offset so that every base and immediate pair is covered.
 wire [31:0] rs1=va-{{20{imm[11]}},imm};
 wire [31:0] inst=ld ? {imm,5'd1,uns,size,5'd3,7'h03} :
                       {imm[11:5],5'd2,5'd1,1'b0,size,imm[4:0],7'h23};
 RiscvTrans spec("""+wiring+""");
 function automatic logic ptr(input logic [31:0] p);
   return p[31:30]==0 && (p & 32'hdf)==1;
 endfunction
 function automatic logic leaf(input logic [31:0] p, input logic data_access, input logic user_mode);
   return p[31:30]==0 && p[0] && p[6] && (!p[2] || p[1]) &&
     (user_mode ? p[4] : (!p[4] || (data_access && status[18]))) &&
     (data_access ? (ld ? p[1] || (status[19] && p[3]) : p[2] && p[7]) : p[3]);
 endfunction
 wire [1:0] mode=status[17] ? status[12:11] : priv;
 wire domain=satp[31] && priv!=2 && mode!=2 && size!=3 && !(ld && uns && size==2);
 wire im=priv!=3, dm=mode!=3;
 wire fi=!im || (ptr(ir) ? leaf(il,0,priv==0) : leaf(ir,0,priv==0) && ir[19:10]==0);
 wire fd=!dm || (ptr(dr) ? leaf(dl,1,mode==0) : leaf(dr,1,mode==0) && dr[19:10]==0);
 wire [31:0] ip=!im ? pc : (ptr(ir) ? {il[29:10],pc[11:0]} : {ir[29:20],pc[21:0]});
 wire [31:0] dp=!dm ? va : (ptr(dr) ? {dl[29:10],va[11:0]} : {dr[29:20],va[21:0]});
 wire [5:0] width=6'd8<<size;
 wire [31:0] mask=32'hffffffff>>(32-width);
 wire di, dd, xi, xd, ri, rd;
 wire [31:0] pi, pd;
 WalkPair fetch(ir,il,pc,status,priv,tlb_mmu_pkg::ACC_FETCH,di,xi,ri,pi);
 WalkPair store(dr,dl,va,status,priv,ld ? tlb_mmu_pkg::ACC_LOAD : tlb_mmu_pkg::ACC_STORE,dd,xd,rd,pd);
 assign badClass=domain && ((di!=fi)!=xi || (dd!=fd)!=xd);
 assign badPA=domain && ((fi && pi!=ip) || (fi && aligned && fd && pd!=dp));
 wire active=ld ? spec.io_mem_read_valid : spec.io_mem_write_valid;
 assign badEnable=domain && ((active!=(di && aligned && dd))!=(di && aligned && dd && (xi || xd)));
 assign iPointer=domain && xi && ri && ir[31:30]==0 && il[31:30]==0 && dd && !xd;
 assign dPointer=domain && xd && rd && dr[31:30]==0 && dl[31:30]==0 && fi;
 assign iHigh=domain && xi && !ri && dd && !xd;
 assign dHigh=domain && xd && !rd && fi;
 wire fault=!(fi && aligned && fd);
 wire [31:0] expected=!fi ? 12 : (!aligned ? (ld ? 4 : 6) : (ld ? 13 : 15));
 wire toS=priv!=3 && deleg[expected[4:0]];
 wire [31:0] cause=toS ? spec.io_next_privilege_csr_scause : spec.io_next_privilege_csr_mcause;
 wire [31:0] tval=toS ? spec.io_next_privilege_csr_stval : spec.io_next_privilege_csr_mtval;
 wire [31:0] epc=toS ? spec.io_next_privilege_csr_sepc : spec.io_next_privilege_csr_mepc;
 wire [31:0] npc=spec.io_next_pc, post=spec.io_next_privilege_csr_mstatus;
 wire [31:0] base=(toS ? stvec : mtvec) & 32'hfffffffc;
 wire [31:0] saved=toS ? ((status & ~32'h122) | {23'b0,priv[0],2'b0,status[1],5'b0}) :
                         ((status & ~32'h1888) | {19'b0,priv,3'b0,status[3],7'b0});
 // Check both interrupt-enable stacks and saved privileges, including the untargeted bank.
 assign badStatus=domain && |((post ^ (fault ? saved : status)) & 32'h19aa);
 assign badNext=domain && npc!=(fault ? base : pc+4);
 assign badMode=domain && !fault && spec.io_next_privilege_mode!=priv;
 assign vecS=domain && fault && toS && stvec[1:0]==1 && stvec[31:2]!=mtvec[31:2];
 assign vecM=domain && fault && !toS && mtvec[1:0]==1 && stvec[31:2]!=mtvec[31:2];
 assign badDest=domain && fault && spec.io_next_privilege_mode!=(toS ? 1 : 3);
 assign badEpc=domain && fault && epc!=pc;
 assign badCause=domain && fault && cause!=expected;
 assign toSupervisor=domain && fault && toS;
 assign fromMachine=domain && priv==3 && expected==15 && fault && deleg[15];
 assign badTval=domain && fault && tval!=(!fi ? pc : va);
 assign fetchFirst=domain && !fi && !aligned && !fd;
 assign alignFirst=domain && fi && !aligned && !fd;
 assign faultPage=domain && fi && aligned && !fd && ptr(dr);
 assign badTrap=domain && (spec.io_commit_exception!=!(fi && aligned && fd));
 assign badWrite=domain && (spec.io_mem_write_valid!=(!ld && fi && aligned && fd) || spec.io_mem_read_valid!=(ld && fi && aligned && fd));
 assign badFetch=domain && fi && spec.io_fetch_0_addr!=ip;
 wire [31:0] lane=data >> {va[1:0],3'b0};
 wire [31:0] extended=size==0 ? {{24{!uns && lane[7]}},lane[7:0]} :
   size==1 ? {{16{!uns && lane[15]}},lane[15:0]} : lane;
 wire [31:0] extracted=lsu_pkg::extract_data(data,pd[lsu_pkg::OW-1:0],inst[14:12]);
 // Forwarded and MMIO words start at byte zero. The observer restores
 // their position in the aligned word before CheckerWithAction reads it.
 wire [31:0] positioned=data << {va[1:0],3'b0};
 assign badRealign=domain && ld && aligned &&
    lsu_pkg::extract_data(positioned,va[lsu_pkg::OW-1:0],inst[14:12])!=
    lsu_pkg::extract_data(data,'0,inst[14:12]);
 assign badExtract=domain && ld && !fault && spec.io_next_reg_3!=extracted;
 assign badGpr=domain && spec.io_next_reg_3!=(ld && !fault ? extended : old);
 assign badData=domain && fi && aligned && fd && (ld ?
   (spec.io_mem_read_addr!=dp || spec.io_mem_read_memWidth!=width) :
   (spec.io_mem_write_addr!=dp ||
   spec.io_mem_write_memWidth!=width || ((spec.io_mem_write_data^data)&mask)!=0));
 assign badWalkI=domain && (spec.io_tlb_Anotherread_4_valid!=im ||
   spec.io_tlb_Anotherread_5_valid!=(im && ptr(ir)) ||
   (im && spec.io_tlb_Anotherread_4_addr!={satp[19:0],pc[31:22],2'b0}) ||
   (im && ptr(ir) && spec.io_tlb_Anotherread_5_addr!={ir[29:10],pc[21:12],2'b0}));
 assign badWalkD=domain && (spec.io_tlb_Anotherread_1_valid!=(fi && aligned && dm) ||
   spec.io_tlb_Anotherread_2_valid!=(fi && aligned && dm && ptr(dr)) ||
   (fi && aligned && dm && spec.io_tlb_Anotherread_1_addr!={satp[19:0],va[31:22],2'b0}) ||
   (fi && aligned && dm && ptr(dr) && spec.io_tlb_Anotherread_2_addr!={dr[29:10],va[21:12],2'b0}));
 wire good=domain && fi && aligned && fd && im && dm;
 assign largePage=good && !ptr(ir) && !ptr(dr);
 assign smallPage=good && ptr(ir) && ptr(dr);
 assign mixed=domain && fi && aligned && fd && !im && dm;
 assign fetchDenied=domain && !fi;
 assign loadDenied=domain && ld && fi && aligned && !fd;
 assign signByte=good && ld && size==0 && !uns && va[1:0]==3 && lane[7];
 assign zeroHalf=good && ld && size==1 && uns && va[1] && lane[15];
 assign storeDenied=domain && !ld && fi && aligned && !fd;
 wire [31:0] leafD=ptr(dr) ? dl : dr;
 assign wrapLoad=good && ld && imm[11] && va>rs1;
 assign wrapStore=good && !ld && !imm[11] && va<rs1;
 assign mxrRead=good && ld && status[19] && leafD[3] && !leafD[1];
 assign noDirty=good && ld && !leafD[7];
 assign sumStore=good && !ld && mode==1 && status[18] && (ptr(dr) ? dl[4] : dr[4]);
endmodule
""")
bad = "badRealign badExtract badGpr badNext badStatus badMode badDest badEpc badCause badTval badTrap badWrite badFetch badData badWalkI badWalkD badClass badPA badEnable".split()
cover = "wrapLoad wrapStore mxrRead noDirty loadDenied signByte zeroHalf vecS vecM toSupervisor fromMachine fetchFirst alignFirst faultPage largePage smallPage mixed fetchDenied storeDenied sumStore iPointer dPointer iHigh dHigh".split()
tests = {k: wire(k) for k in bad+cover}
check(out, "sv32", tests, set(bad), "ld uns imm rs1 data old lane extended extracted pc va priv status post saved npc mtvec stvec satp ir il dr dl size aligned deleg toS epc cause tval fi fd ip dp di dd xi xd pi pd", dut)
