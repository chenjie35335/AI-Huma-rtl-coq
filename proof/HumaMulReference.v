(* Exact VerilRocq expression evaluations for the generated reference
   candidates. Coverage ends at the candidate, before the rd/valid muxes.
   The harness must establish common operands and assignment stability. *)
From Stdlib Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaCsrChecker.
From Huma Require Import HumaMul.
Require Import RiscvTrans_Circuit.
Import ListNotations SZNotations.
#[local] Existing Instance HumaCsrChecker.vids.
#[local] Existing Instance HumaCsrChecker.vops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.

Section Reference.
Context (decls : Decls) (fs : Funcs) (pos : hpath) (iw : IFW) (updates : NW).
Let rd := wfind decls pos iw updates.
Let ev := evalExpr decls fs pos iw updates.
Hypothesis settled : forall b n x e,
  In b [items_194;items_196;items_197] ->
  item_at n b = Some (net x e) -> rd x = ev e.

Ltac use_item b n :=
  let m := eval cbn [item_at b] in (item_at n b) in
  lazymatch m with
  | Some (VModuleItemNonPort (VNonPortModuleOrGenerateItem (VModuleOrGenerateItemCommon
    (VModuleCommonItemContAssign (VContAssignNet (VAssignsOne (VAssignO (sv_expr_id ?x) ?e))))))) =>
      rewrite (settled b n x e ltac:(cbn [In]; auto) eq_refl);
      unfold ev; cbn [evalExpr sv_expr_id econs evalPriLiteral sfbits]; fold rd
  end.

Context (a b : Z).
Hypotheses (A : 0 <= a < 2^32) (B : 0 <= b < 2^32)
  (Au : rd w_candidate_9 = bv 32 a) (Bu : rd w__GEN_616 = bv 32 b)
  (As : rd w__T_193 = bv 32 a) (Bs : rd w__T_194 = bv 32 b).
Lemma signed_candidate :
  rd w__T_624 = bv 64 ((signExtend 32 a * signExtend 32 b) mod 2^64).
Proof.
  use_item items_196 17%nat. rewrite As,Bs.
  change (Sret (HMapBits (prod_raw 64 #{a,32,false} #{b,32,false})) =
          bv 64 ((signExtend 32 a * signExtend 32 b) mod 2^64)).
  rewrite prod_correct by lia. reflexivity.
Qed.
Lemma unsigned_resize z : 0 <= z < 2^32 ->
  szUnsigned (resize 64 #{z,32,false}) = #{z,64,false}.
Proof.
  intro H. assert (W : 0 <= z < 2^64) by lia.
  change (#{Z.land (((z mod 2^32) mod 2^64) mod 2^64) (Z.ones 64),64,false} = #{z,64,false}).
  rewrite Z.land_ones by lia. rewrite !Zmod_mod. now rewrite (Z.mod_small z _ H), (Z.mod_small z _ W).
Qed.
Lemma unsigned_candidate :
  rd w__T_611 = bv 64 ((a * b) mod 2^64).
Proof.
  use_item items_194 43%nat. rewrite Au,Bu.
  change (Sret (HMapBits (szUnsigned (resize 64 (szBMul
    (szUnsigned (resize 64 #{a,32,false})) (szUnsigned (resize 64 #{b,32,false})))))) =
    bv 64 ((a*b) mod 2^64)).
  rewrite !unsigned_resize by assumption.
  change (bv 64 (Z.land ((((a mod 2^64) * (b mod 2^64)) mod 2^64) mod 2^64) (Z.ones 64)) =
          bv 64 ((a*b) mod 2^64)).
  rewrite Z.land_ones by lia. rewrite !Zmod_mod, <- Z.mul_mod by lia. reflexivity.
Qed.
Lemma rs2_unsigned : rd w__T_635 = bv 33 b.
Proof.
  use_item items_197 55%nat. rewrite Bu.
  change (Sret (HMapBits (szUnsigned (resize 33
       (szBOr #{0,33,false}
          (szBShl (szUnsigned (resize 33 #{b,32,false})) #{0,32,false}))))) = bv 33 b).
  assert (W : 0 <= b < 2^33) by lia.
  assert (C : resize 33 #{b,32,false} = #{b,33,false}).
  { change (#{Z.land (((b mod 2^32) mod 2^33) mod 2^33) (Z.ones 33),33,false} = #{b,33,false}).
    rewrite Z.land_ones by lia. rewrite !Zmod_mod. now rewrite (Z.mod_small b _ B), (Z.mod_small b _ W). }
  rewrite C.
  change (Sret (HMapBits (resize 33 #{Z.lor 0 (((Z.shiftl (b mod 2^33) 0) mod 2^33) mod 2^33),33,false})) = bv 33 b).
  rewrite mask_33, Z.lor_0_l, Z.shiftl_0_r, !Zmod_mod, (Z.mod_small _ _ W). reflexivity.
Qed.
Lemma mixed_candidate :
  rd w__T_639 = bv 64 ((signExtend 32 a * b) mod 2^64).
Proof.
  assert (P : rd w__T_636 = bv 65 ((signExtend 32 a * b) mod 2^65)).
  { use_item items_197 56%nat. rewrite As,rs2_unsigned.
    change (Sret (HMapBits (prod_raw 65 #{a,32,false} #{b,33,false})) =
            bv 65 ((signExtend 32 a * b) mod 2^65)).
    rewrite prod_correct by lia. rewrite (signExtend_nop 32 33 b) by lia. reflexivity. }
  use_item items_197 57%nat. rewrite P.
  set (p := signExtend 32 a * b).
  change (bv 64 (bitSlice ((p mod 2^65) mod 2^65) 0 64) = bv 64 (p mod 2^64)).
  rewrite Zmod_mod, bitSlice_alt by lia. unfold bitSlice'. rewrite Z.sub_0_r.
  change (bv 64 ((p mod 2^65 / 1) mod 2^64) = bv 64 (p mod 2^64)).
  rewrite Z.div_1_r, Z.mod_mod_divide; [reflexivity|exists 2; reflexivity].
Qed.
Definition candidate op := match op with
  | MUL | MULHU => w__T_611
  | MULH => w__T_624
  | MULHSU => w__T_639
  end.

Lemma reference_product op :
  rd (candidate op) = bv 64 (product op a b mod 2^64).
Proof. destruct op; [exact unsigned_candidate|exact signed_candidate|exact mixed_candidate|exact unsigned_candidate]. Qed.

Definition selected op :=
  let lo := match op with MUL => 0 | _ => 32 end in
  ev (VExprPriSelectConstRange (VExprId (candidate op))
    (VExprPriLiteral (VDecimalNumberNB (31+lo))) (VExprPriLiteral (VDecimalNumberNB lo))).
Lemma reference_result op : selected op = bv 32 (expected op a b).
Proof.
  unfold selected,ev. cbn [evalExpr]. fold rd. rewrite reference_product.
  set (z := product op a b). unfold expected. fold z. destruct op.
  { change (bv 32 (bitSlice ((z mod 2^64) mod 2^64) 0 32) = bv 32 (z mod 2^32)).
    rewrite Zmod_mod,bitSlice_alt by lia. unfold bitSlice'. rewrite Z.sub_0_r.
    change (bv 32 ((z mod 2^64 / 1) mod 2^32) = bv 32 (z mod 2^32)).
    rewrite Z.div_1_r, Z.mod_mod_divide; [reflexivity|exists (2^32); reflexivity]. }
  all: change (bv 32 (bitSlice ((z mod 2^64) mod 2^64) 32 64) = bv 32 (z / 2^32 mod 2^32));
    rewrite Zmod_mod, bitSlice_alt by lia; unfold bitSlice'; rewrite halves; reflexivity.
Qed.

Theorem mul_core_reference op :
  exists snap,
    mul_core_Verification.generated_cycle mul_core_Verification.NoChildren
      (inputs (code op) a b) HMapEmpty snap /\
    sfind 4%nat (fst snap) = selected op.
Proof.
  exists (run op a b). split; [apply cycle_exact; reflexivity|].
  rewrite reference_result. exact (observe_run op a b A B).
Qed.
End Reference.
Print Assumptions mul_core_reference.
