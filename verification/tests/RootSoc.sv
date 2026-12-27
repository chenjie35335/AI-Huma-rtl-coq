// Switch satp in S mode while executing an identity mapping.
// The test drives only memory reads, reset and external input pins.
module RootSoc import ttg_cfg_pkg::*; ();
 bit clk, rst_n;
 logic [5:0] arid,rid;
 logic [31:0] addr,base;
 logic [7:0] arlen,remain;
 logic arvalid,rvalid,rready;
 logic [255:0] data;
 logic [31:0] insn[0:63],pte,pointer;
 bit branch_pte;
 int cycle;
 soc_top soc(
 .clk,.clk_cpu(clk),.rst_n,.huma_sel(3'd0),
 .d_arvalid(arvalid),.d_arready(!rvalid),.d_arid(arid),.d_araddr(addr),.d_arlen(arlen),
 .d_rvalid(rvalid),.d_rready(rready),.d_rdata(data),.d_rid(rid),
 .d_awready('1),.d_wready('1),.d_bvalid('0),.d_bid('0),.d_bresp('0),
 .env_modeled('0),.env_rdata('0),
 .interrupt_inject_external_irq_pending('0),.interrupt_inject_external_irq_pending_valid('1),
 .interrupt_inject_supervisor_external_irq_pending('0),.interrupt_inject_supervisor_external_irq_pending_valid('1),
 .interrupt_inject_timer_irq_pending('0),.interrupt_inject_timer_irq_pending_valid('1));
 always #5 clk=!clk;
 initial begin
   branch_pte=$test$plusargs("two_levels");
   if(!$value$plusargs("pte=%h",pte)) pte=32'hcb;
   if(!$value$plusargs("pointer=%h",pointer)) pointer=32'hc01;
   for(int i=0;i<64;i++) begin
     insn[i]=32'h00000013;
     void'($value$plusargs($sformatf("i%0d=%%h",i),insn[i]));
   end
   repeat(5) @(negedge clk); rst_n=1;
   repeat(450) @(negedge clk); $finish;
 end
 always_comb begin
   for(int w=0;w<8;w++) begin
      case (base)
        4096,8192: data[32*w+:32]=branch_pte ? pointer : pte;
        12288: data[32*w+:32]=pte;
        default: data[32*w+:32]=base<256?insn[base[7:2]+w]:32'h00000013;
      endcase
   end
 end
 always @(posedge clk) begin
   cycle<=cycle+1;
   if(!rst_n) rvalid<=0;
   else if(arvalid&&!rvalid) begin
     $display("req %d addr %h",cycle,addr);
     base<=addr; remain<=arlen; rvalid<=1; rid<=arid;
   end else if(rvalid&&rready) begin
     base<=base+32; remain<=remain-1; rvalid<=remain!=0;
   end
 end
 `define CK soc.checker_i
 always @(negedge clk) if(`CK.io_instCommit_valid&&!`CK.reset)
   $display("cycle=%0d pc=%h insn=%h excp=%b irq=%b satp=%h mode=%h tlb4=%h/%h tlb5=%h/%h",
     cycle,`CK.io_instCommit_pc,`CK.io_instCommit_inst,`CK.io_instCommit_excp,`CK.io_interrupt,
     `CK.io_nextPrivilege_csr_satp,`CK.io_nextPrivilege_mode,
     `CK.io_tlb_4_addr,`CK.specCore_io_tlb_Anotherread_4_addr,
     `CK.io_tlb_5_addr,`CK.specCore_io_tlb_Anotherread_5_addr);
endmodule
