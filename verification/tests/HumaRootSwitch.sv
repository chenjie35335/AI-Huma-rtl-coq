// Isolated seven-port DTLB. The PTW response is an input to this test.
module HumaRootSwitch;
  import tlb_mmu_pkg::*;
  logic clk, rst_n, fence, cancel, ptw_resp_valid, resp_valid[7], ptw_req_valid;
  logic [31:0] satp, resp_paddr[7];
  logic [1:0] resp_result[7];
  logic [21:0] root;
  tlb_mmu_ptw_resp_t ptw_resp;
  tlb_mmu_core #(.LANES(7),.LD_LANES(4),.ENTRIES(64)) dut (
   .clk,.rst_n,.fence,.cancel,.satp,.privilege(2'd1),.mxr(1'b0),.sum(1'b0),.mprv(1'b0),.mpp(2'b0),
   .req_valid('{0:1'b1,4:1'b1,default:1'b0}),.req_vaddr('{default:32'h40010434}),
   .ptw_req_ready(1'b1),.ptw_resp_valid,.ptw_resp,.resp_valid,.resp_result,.resp_paddr,
   .ptw_req_valid,.ptw_req_vpn(),.ptw_req_root_ppn(root),.ptw_resp_consumed(),.ptw_flush());
  task tick; #1;clk=1;#1;clk=0;#1; endtask
  task check(input bit glb, diff, sf);
    rst_n=0;fence=0;cancel=0;satp=32'h8048_0000;ptw_resp='0;ptw_resp_valid=0;tick();
    rst_n=1;#1;
    if(!ptw_req_valid || root!=22'h80000)$fatal(1,"no walk");tick();
    ptw_resp='{fault:1'b0,vpn:20'h40010,level:1'b0,ppn:20'h81234,perm:glb?8'he7:8'hc7};
    ptw_resp_valid=1;tick();
    ptw_resp_valid=0;cancel=1;tick();
    cancel=0;satp=diff?32'h8088_0001:32'h8048_0001;
    if(sf)begin fence=1;tick();fence=0;end
    #1;
    $display("G=%b ASID_change=%b SFENCE=%b LD=%0d ST=%0d PA=%h PTW=%b root=%h",glb,diff,sf,resp_result[0],resp_result[4],resp_paddr[0],ptw_req_valid,root);
    if(sf || (diff && !glb)) begin
      if(!ptw_req_valid || root!=22'h80001 || resp_result[0]!=RES_MISS || resp_result[4]!=RES_MISS)$fatal(1,"miss");
    end else if(ptw_req_valid || resp_result[0]!=RES_HIT || resp_result[4]!=RES_HIT ||
       resp_paddr[0]!=32'h81234434 || resp_paddr[4]!=32'h81234434)$fatal(1,"hit");
  endtask
  initial begin
    clk=0;
    for(integer t=0;t<8;t++)check(t[2],t[1],t[0]);
    $finish;
  end
endmodule
