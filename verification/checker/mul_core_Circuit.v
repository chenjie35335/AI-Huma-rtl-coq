From Coq Require Import List ZArith Bool PeanoNat.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Instance native_vids : vid_t_c := {| vid_t := nat |}.
#[local] Instance native_vidops : vid_ops := {| vid_eq_dec := Nat.eq_dec |}.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
(* Prepared SV embedded with VerilRocq notation; explicit SV masks preserve arithmetic truncation. *)
Definition sv_expr_id := @VExprId nat.
Local Coercion sv_expr_id : nat >-> VExpr.
Local Notation "'sv_statement' s" := s (in custom ce_top at level 100, s custom ce_stmt at level 97).
Local Notation "'mul_core'" := (0%nat) (in custom ce_top at level 0).
Local Notation "'func3'" := (0%nat) (in custom ce_expr at level 0).
Local Notation "'is_word'" := (1%nat) (in custom ce_expr at level 0).
Local Notation "'src1_rdata'" := (2%nat) (in custom ce_expr at level 0).
Local Notation "'src1_rdata' [ hi : lo ]" := (VExprPriSelectConstRange (VExprId 2%nat) hi lo) (in custom ce_expr at level 0, hi custom ce_expr at level 99, lo custom ce_expr at level 99).
Local Notation "'src1_rdata' [ index ]" := (VExprPriSelect (VExprId 2%nat) index) (in custom ce_expr at level 0, index custom ce_expr at level 99).
Local Notation "'src2_rdata'" := (3%nat) (in custom ce_expr at level 0).
Local Notation "'src2_rdata' [ hi : lo ]" := (VExprPriSelectConstRange (VExprId 3%nat) hi lo) (in custom ce_expr at level 0, hi custom ce_expr at level 99, lo custom ce_expr at level 99).
Local Notation "'src2_rdata' [ index ]" := (VExprPriSelect (VExprId 3%nat) index) (in custom ce_expr at level 0, index custom ce_expr at level 99).
Local Notation "'result'" := (4%nat) (in custom ce_expr at level 0).
Local Notation "'a_signed'" := (5%nat) (in custom ce_expr at level 0).
Local Notation "'b_signed'" := (6%nat) (in custom ce_expr at level 0).
Local Notation "'a_ext'" := (7%nat) (in custom ce_expr at level 0).
Local Notation "'b_ext'" := (8%nat) (in custom ce_expr at level 0).
Local Notation "'prod'" := (9%nat) (in custom ce_expr at level 0).
Local Notation "'prod' [ hi : lo ]" := (VExprPriSelectConstRange (VExprId 9%nat) hi lo) (in custom ce_expr at level 0, hi custom ce_expr at level 99, lo custom ce_expr at level 99).
Local Notation "'prod' [ index ]" := (VExprPriSelect (VExprId 9%nat) index) (in custom ce_expr at level 0, index custom ce_expr at level 99).

Definition generated_module : @VModuleDecl nat := #[
module mul_core (
  input logic [1:0] func3,
  input logic is_word,
  input logic [31:0] src1_rdata,
  input logic [31:0] src2_rdata,
  output logic [31:0] result);
  logic a_signed;
  logic b_signed;
  logic [32:0] a_ext;
  logic [32:0] b_ext;
  logic [63:0] prod;
  always_comb
    begin
      a_signed = ((func3 == 2'd1) || (func3 == 2'd2));
      b_signed = (func3 == 2'd1);
      a_ext = $unsigned($signed($unsigned((33'((((33'd0) | ($unsigned((33'((a_signed && src1_rdata[31])) & 33'h0x1ffffffff)) << 32'd32)) | ($unsigned((33'(src1_rdata) & 33'h0x1ffffffff)) << 32'd0))) & 33'h0x1ffffffff))));
      b_ext = $unsigned($signed($unsigned((33'((((33'd0) | ($unsigned((33'((b_signed && src2_rdata[31])) & 33'h0x1ffffffff)) << 32'd32)) | ($unsigned((33'(src2_rdata) & 33'h0x1ffffffff)) << 32'd0))) & 33'h0x1ffffffff))));
      prod = $unsigned($signed((64'(($signed((64'($signed(a_ext)) & 64'h0xffffffffffffffff)) * $signed((64'($signed(b_ext)) & 64'h0xffffffffffffffff)))) & 64'h0xffffffffffffffff)));
      if (is_word)
        result = $unsigned((32'((((32'd0) | ($unsigned((32'($unsigned((16'((((((((((((((((((16'd0) | ($unsigned((16'($unsigned((1'(((1'd0) | (prod[15] << 32'd0))) & 1'h0x1))) & 16'h0xffff)) << 32'd15)) | ($unsigned((16'($unsigned((1'(((1'd0) | (prod[15] << 32'd0))) & 1'h0x1))) & 16'h0xffff)) << 32'd14)) | ($unsigned((16'($unsigned((1'(((1'd0) | (prod[15] << 32'd0))) & 1'h0x1))) & 16'h0xffff)) << 32'd13)) | ($unsigned((16'($unsigned((1'(((1'd0) | (prod[15] << 32'd0))) & 1'h0x1))) & 16'h0xffff)) << 32'd12)) | ($unsigned((16'($unsigned((1'(((1'd0) | (prod[15] << 32'd0))) & 1'h0x1))) & 16'h0xffff)) << 32'd11)) | ($unsigned((16'($unsigned((1'(((1'd0) | (prod[15] << 32'd0))) & 1'h0x1))) & 16'h0xffff)) << 32'd10)) | ($unsigned((16'($unsigned((1'(((1'd0) | (prod[15] << 32'd0))) & 1'h0x1))) & 16'h0xffff)) << 32'd9)) | ($unsigned((16'($unsigned((1'(((1'd0) | (prod[15] << 32'd0))) & 1'h0x1))) & 16'h0xffff)) << 32'd8)) | ($unsigned((16'($unsigned((1'(((1'd0) | (prod[15] << 32'd0))) & 1'h0x1))) & 16'h0xffff)) << 32'd7)) | ($unsigned((16'($unsigned((1'(((1'd0) | (prod[15] << 32'd0))) & 1'h0x1))) & 16'h0xffff)) << 32'd6)) | ($unsigned((16'($unsigned((1'(((1'd0) | (prod[15] << 32'd0))) & 1'h0x1))) & 16'h0xffff)) << 32'd5)) | ($unsigned((16'($unsigned((1'(((1'd0) | (prod[15] << 32'd0))) & 1'h0x1))) & 16'h0xffff)) << 32'd4)) | ($unsigned((16'($unsigned((1'(((1'd0) | (prod[15] << 32'd0))) & 1'h0x1))) & 16'h0xffff)) << 32'd3)) | ($unsigned((16'($unsigned((1'(((1'd0) | (prod[15] << 32'd0))) & 1'h0x1))) & 16'h0xffff)) << 32'd2)) | ($unsigned((16'($unsigned((1'(((1'd0) | (prod[15] << 32'd0))) & 1'h0x1))) & 16'h0xffff)) << 32'd1)) | ($unsigned((16'($unsigned((1'(((1'd0) | (prod[15] << 32'd0))) & 1'h0x1))) & 16'h0xffff)) << 32'd0))) & 16'h0xffff))) & 32'h0xffffffff)) << 32'd16)) | ($unsigned((32'(prod[15:0]) & 32'h0xffffffff)) << 32'd0))) & 32'h0xffffffff));
      else
        if ((func3 == 2'd0))
          result = prod[31:0];
        else
          result = prod[63:32];
    end
endmodule
].
