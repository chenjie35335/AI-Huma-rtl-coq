// Exercise interrupt timing at retirement with no internal CPU inputs forced.
// +rise selects a transition of MIP[+pin], with SEIP as the default.
// Otherwise run the interrupted CSR cases.
module IdleSoc import ttg_cfg_pkg::*; import csr_pkg::*; ();
 bit clk, rst_n;
 logic [5:0] arid,rid;
 logic [31:0] addr,base;
 logic [7:0] arlen,remain;
 logic arvalid,rvalid,rready;
 logic [255:0] data;
 int cycle,inject,rise,fall,pin,observe;
 // The observer alone selects slot 1 before the requested cycle.
 wire [2:0] selected = cycle < observe ? 3'd1 : 3'd0;
 bit combined_irq;
 wire pulse=(rise>=0 && cycle>=rise && cycle<fall);
 logic [31:0] insn[0:7];
 wire seip=pin==9 && pulse;
 wire meip=pin==11 && pulse;
 wire timer=(rise<0 || combined_irq) ? (cycle<35 || cycle==inject) : (pin==7 && pulse);
 soc_top soc(
 .clk,.clk_cpu(clk),.rst_n,.huma_sel(selected),
 .d_arvalid(arvalid),.d_arready(!rvalid),.d_arid(arid),.d_araddr(addr),.d_arlen(arlen),
 .d_rvalid(rvalid),.d_rready(rready),.d_rdata(data),.d_rid(rid),
 .d_awready('1),.d_wready('1),.d_bvalid('0),.d_bid('0),.d_bresp('0),
 .env_modeled('0),.env_rdata('0),
 .interrupt_inject_external_irq_pending(meip),.interrupt_inject_external_irq_pending_valid(rise>=0 && pin==11),
 .interrupt_inject_supervisor_external_irq_pending(seip),.interrupt_inject_supervisor_external_irq_pending_valid(rise>=0 && pin==9),
 .interrupt_inject_timer_irq_pending(timer),.interrupt_inject_timer_irq_pending_valid('1));
 always #5 clk=!clk;
 initial begin
   combined_irq=$test$plusargs("combined_irq");
   if(!$value$plusargs("observe=%d",observe)) observe=0;
   if(!$value$plusargs("pin=%d",pin)) pin=9;
   if(!$value$plusargs("rise=%d",rise)) rise=-1;
   if(!$value$plusargs("fall=%d",fall)) fall=300;
   if(!$value$plusargs("irq=%d",inject)) inject=-1;
   for(int i=0;i<8;i++) insn[i]=32'h00000013;
   if (rise>=0 && !combined_irq) begin
     insn[0]=32'h00100093; // addi x1,x0,1
   end else begin
     insn[0]=32'h344020f3; // csrr x1,mip
     insn[1]=32'h30409073; // csrw mie,x1
     insn[2]=32'h30045073; // csrwi mstatus,8
     insn[3]=32'h3400d073; // csrwi mscratch,1
   end
   for(int i=0;i<8;i++) void'($value$plusargs($sformatf("i%0d=%%h",i),insn[i]));
   repeat(5) @(negedge clk); rst_n=1;
   repeat(rise>=0 && !combined_irq?62:160) @(negedge clk); $finish;
 end
 always_comb begin
   for(int w=0;w<8;w++) data[32*w+:32]=base==0?insn[w]:32'h00000013;
 end
 `define CK soc.checker_i
 `define CS soc.u_core.u_back.u_csr
 `define WB soc.u_core.u_back.u_csr.u_wbuf
 always @(posedge clk) begin
   if ((rise>=0 || observe>0) && |soc.rob_commit_commit_entry_valid)
     $display("cycle=%0d ROB=%h seip=%b meip=%b mtip=%b sel=%d",cycle,soc.rob_commit_commit_entry_valid,seip,meip,timer,selected);
   cycle<=cycle+1;
   if(!rst_n) rvalid<=0;
   else if(arvalid&&!rvalid) begin
     base<=addr; remain<=arlen; rvalid<=1; rid<=arid;
   end else if(rvalid&&rready) begin
     base<=base+32; remain<=remain-1; rvalid<=remain!=0;
   end
   if(rst_n&&(`WB.exe_we||`CS.exe2csr_re||`WB.commit||`WB.drop||`CS.rob2csr_interrupt_resp||timer&&cycle>35))
     $display("cycle=%0d timer=%b re=%b we=%b ex=%h resp=%b commit=%b drop=%b pending=%b fire=%b idx=%h data=%h",
       cycle,timer,`CS.exe2csr_re,`WB.exe_we,`WB.exe_idx,`CS.rob2csr_interrupt_resp,`WB.commit,`WB.drop,`WB.we_q,`WB.commit_fire,`WB.pending_idx,`WB.commit_wdata);
 end
 always @(negedge clk) if(`CK.io_instCommit_valid&&!`CK.reset)
    $display("cycle=%0d pc=%h insn=%h excp=%b irq=%b NPC=%h/%h MIE=%h MIP=%h/%h MSTATUS=%h MSCRATCH=%h/%h RD=%h/%h",
     cycle,`CK.io_instCommit_pc,`CK.io_instCommit_inst,`CK.io_instCommit_excp,`CK.io_interrupt,`CK.io_instCommit_npc,`CK.specCore_io_next_pc,
     `CK.io_nextPrivilege_csr_mie,`CK.io_nextPrivilege_csr_mip,`CK.specCore_io_next_privilege_csr_mip,`CK.io_nextPrivilege_csr_mstatus,`CK.io_nextPrivilege_csr_mscratch,`CK.specCore_io_next_privilege_csr_mscratch,
     `CK.io_writeback_rdData,`CK.specCore_io_commit_rdData);
endmodule
