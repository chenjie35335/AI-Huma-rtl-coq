#!/usr/bin/env python3
"""Check direct-mode trap, Store and next-PC formulas against RiscvTrans."""
from pathlib import Path
from huma_smt_comb import check, connect, wire

out = Path("build/huma-direct")
out.mkdir(parents=True, exist_ok=True)
pins = dict(io_valid="1'b1", io_now_pc="{pc,2'b00}", io_now_privilege_mode="priv",
            io_now_privilege_csr_mstatus="status", io_now_privilege_csr_satp="satp",
            io_now_privilege_csr_misa="misa", io_fetch_0_data="x[15:0]", io_fetch_1_data="x[31:16]")
pins.update({f"io_now_reg_{i}": f"bank[{i}]" for i in range(1, 32)})
wiring = connect(pins)
src = out / "Direct.sv"
src.write_text("""module Direct(input logic [31:0] x, satp, status, misa, input logic [29:0] pc,
 input logic [31:1][31:0] bank, input logic [1:0] priv, output logic [2:0] f, output logic arithmetic, direct, trap, muldiv, failStore, translatedTrap, badEn, badAddr, badWidth, badData, coverStore, badBranch, badJump, badJalr, badNpc, coverBranch, coverJump, coverJalr);
 RiscvTrans spec("""+wiring+""");
 wire [6:0] op=x[6:0], g=x[31:25];
 assign f=x[14:12];
 assign muldiv=op==51 && g==1;
 assign arithmetic=op==23 || op==55 ||
   (op==51 && (g==0 || g==1 || (g==32 && (f==0 || f==5)))) ||
   (op==19 && ((f!=1 && f!=5) || g==0 || (g==32 && f==5)));
 assign direct=!satp[31] || priv==3;
 wire store=op==35 && f<=2;
 wire [31:0] rs1=x[19:15]==0 ? 0 : bank[x[19:15]];
 wire [1:0] off=rs1[1:0]+x[8:7];
 wire unaligned=(f==2 && off!=0) || (f==1 && off[0]);
 wire dataDirect=!satp[31] || (priv==3 && (!status[17] || status[12:11]==3));
 assign failStore=store && direct && dataDirect && (trap!=unaligned);
 assign translatedTrap=store && satp[31] && priv==3 && status[17] && status[12:11]==1 && !unaligned && trap;
 wire [31:0] rs2=x[24:20]==0 ? 0 : bank[x[24:20]];
 wire [31:0] addr=rs1+{{20{x[31]}},x[31:25],x[11:7]};
 wire [5:0] width=6'd8 << f;
 wire [31:0] mask=32'hffffffff >> (32-width);
 assign coverStore=store && direct && dataDirect && !unaligned;
 assign badEn=store && direct && dataDirect && (spec.io_mem_write_valid!=!unaligned);
 assign badAddr=coverStore && spec.io_mem_write_addr!=addr;
 assign badWidth=coverStore && spec.io_mem_write_memWidth!=width;
 assign badData=coverStore && ((spec.io_mem_write_data^rs2)&mask)!=0;
 wire [31:0] here={pc,2'b00};
 wire [31:0] branch=here+{{19{x[31]}},x[31],x[7],x[30:25],x[11:8],1'b0};
 wire [31:0] jump=here+{{11{x[31]}},x[31],x[19:12],x[20],x[30:21],1'b0};
 wire [31:0] jalr=(rs1+{{20{x[31]}},x[31:20]}) & 32'hfffffffe;
 wire taken=(f==0 && rs1==rs2) || (f==1 && rs1!=rs2) ||
  (f==4 && $signed(rs1)<$signed(rs2)) || (f==5 && $signed(rs1)>=$signed(rs2)) ||
  (f==6 && rs1<rs2) || (f==7 && rs1>=rs2);
 wire [31:0] target=taken ? branch : here+4;
 wire [31:0] npc=spec.io_next_pc;
 assign coverBranch=direct && op==99 && f!=2 && f!=3;
 assign coverJump=direct && op==111;
 assign coverJalr=direct && op==103 && f==0;
 assign badBranch=coverBranch && (trap!=(target[1] && !misa[2]) || (!trap && npc!=target));
 assign badJump=coverJump && (trap!=(jump[1] && !misa[2]) || (!trap && npc!=jump));
 assign badJalr=coverJalr && (trap!=(jalr[1] && !misa[2]) || (!trap && npc!=jalr));
 assign badNpc=(coverStore || (direct && arithmetic)) && npc!=here+4;
 assign trap=spec.io_commit_exception;
endmodule
""")
tests = {
    **{k: wire(k) for k in ("badEn", "badAddr", "badWidth", "badData")},
    **{f"store_{8 << i}": f"(and {wire('coverStore')} (= {wire('f')} #b{i:03b}))" for i in range(3)},
    **{f"badBranch_{i}": f"(and {wire('badBranch')} (= {wire('f')} #b{i:03b}))"
       for i in (0, 1, 4, 5, 6, 7)},
    **{k: wire(k) for k in ("badJump", "badJalr", "badNpc", "coverBranch", "coverJump", "coverJalr")},
    **{f"jal_plus_two_c{c}": f"(and {wire('coverJump')} (= {wire('x')} #x0020006f) (= ((_ extract 2 2) {wire('misa')}) #b{c}) " + (wire("trap") if c == 0 else "(not "+wire("trap")+")") + ")" for c in (0, 1)},
    "store_fault": wire("failStore"),
    "mprv_sv32_store": wire("translatedTrap"),
    "direct_fault": f"(and {wire('arithmetic')} {wire('direct')} {wire('trap')})",
    "machine_sv32_mul": f"(and {wire('muldiv')} (= {wire('priv')} #b11) (= ((_ extract 31 31) {wire('satp')}) #b1))",
    "sv32_invalid_root": f"(and {wire('muldiv')} (= {wire('priv')} #b01) (not {wire('direct')}) {wire('trap')})",
}
violations = {"badEn", "badAddr", "badWidth", "badData", "badJump",
              "badJalr", "badNpc", "store_fault", "direct_fault"}
violations.update(name for name in tests if name.startswith("badBranch_"))
check(out, "integer", tests, violations, "here x priv status satp misa rs1 rs2 trap npc")
