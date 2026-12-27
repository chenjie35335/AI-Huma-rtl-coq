From Coq Require Import List ZArith Bool PeanoNat.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
Local Open Scope Z_scope.
From HumaPtw Require Export CircuitNotation.

Definition generated_module : @VModuleDecl SignalIds.vid := #[
module ptw_walk_pte (
  input logic [31:0] pte,
  input logic level,
  output logic fault,
  output logic pointer,
  output logic leaf,
  output logic [19:0] ppn,
  output logic [7:0] perm);
  logic [63:0] pte_w;
  logic v;
  logic r;
  logic w;
  logic x;
  logic rsvd_hi;
  logic reserved;
  logic is_leaf_enc;
  logic misaligned;
  assign pte_w = $unsigned((64'(pte) & 64'h0xffffffffffffffff));
  assign v = pte_w[0];
  assign r = pte_w[1];
  assign w = pte_w[2];
  assign x = pte_w[3];
  assign rsvd_hi = ((($signed(32'd32)) == $signed(32'd64)) && (pte_w[63:54] != 10'd0));
  assign reserved = (((!v) || ((!r) && w)) || rsvd_hi);
  assign is_leaf_enc = (r || x);
  assign misaligned = (level && (pte_w[19:10] != 10'd0));
  always_comb
    begin
      fault = 1'b0;
      pointer = 1'b0;
      leaf = 1'b0;
      if (reserved)
        fault = 1'b1;
      else
        if (is_leaf_enc)
          begin
            fault = misaligned;
            leaf = (!misaligned);
          end
        else
          if ((level == 1'd0))
            fault = 1'b1;
          else
            pointer = 1'b1;
    end
  assign ppn = pte_w[29:10];
  assign perm = pte_w[7:0];
endmodule
].

Import ListNotations.
Definition generated_inputs : list SignalIds.vid := fst (getIOIds generated_module).
Definition generated_outputs : list SignalIds.vid := snd (getIOIds generated_module).
Definition generated_registers : list SignalIds.vid := [].
