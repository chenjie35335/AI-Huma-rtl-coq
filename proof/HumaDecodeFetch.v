From Coq Require Import List ZArith Bool PeanoNat Lia.
From coqutil.Z Require Import BitOps.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
Require Import RiscvTrans_Circuit.
From Huma Require Import HumaCsrChecker HumaDecodeRead.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Existing Instance HumaCsrChecker.vids.
#[local] Existing Instance HumaCsrChecker.vops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Section Encode.
Context (decls : Decls) (fs : Funcs) (pos : hpath) (iw : IFW) (updates : NW).
Let rd := wfind decls pos iw updates.
Hypothesis settled : decode_settled decls fs pos iw updates.

Lemma fetch_encoding lo hi :
  rd w_io_fetch_0_data = bv 16 lo ->
  rd w_io_fetch_1_data = bv 16 hi ->
  0 <= lo < 2^16 -> 0 <= hi < 2^16 ->
  rd w_encoding = bv 32 (Z.lor (Z.shiftl hi 16) lo).
Proof.
  intros L H LR HR.
  unfold rd.
  let item := eval cbv [item_at items_128] in (item_at 6 items_128) in
  lazymatch item with
  | Some (VModuleItemNonPort (VNonPortModuleOrGenerateItem (VModuleOrGenerateItemCommon
    (VModuleCommonItemContAssign (VContAssignNet (VAssignsOne (VAssignO (sv_expr_id ?x) ?e))))))) =>
      rewrite (settled 128%nat 6%nat x e eq_refl)
  end.
  cbn [evalExpr sv_expr_id sfbits evalPriLiteral econs]. fold rd. rewrite L,H.
  cbv [sz_unsigned sz_b_and sz_b_or sz_b_shl sz_cast_v szCast'
       Z.leb Z.eqb Z.max Pos.eqb Pos.compare Pos.compare_cont Z.compare sfbits bv evalPriLiteral
       hbits binOpFunc SZ_sz_ops szCastV szUnsigned szBAnd szBOr szBShl szNorm szNormZ snof szof zof].
  replace ((4294967295 mod 2^32) mod 2^32) with (Z.ones 32) by reflexivity.
  replace (16 mod 2^32) with 16 by reflexivity.
  rewrite !Zmod_0_l, Z.lor_0_l, Z.shiftl_0_r.
  repeat rewrite Z.land_ones by easy.
  repeat rewrite Zmod_mod.
  assert (SR : 0 <= Z.shiftl hi 16 < 2^32).
  { rewrite Z.shiftl_mul_pow2 by easy. lia. }
  rewrite (Z.mod_small _ _ LR), (Z.mod_small _ _ HR),
    (Z.mod_small hi (2^32)) by lia.
  rewrite (Z.mod_small lo (2^32)) by lia.
  rewrite (Z.mod_small _ _ SR).
  rewrite <- Z.land_ones, Z.land_lor_distr_l by easy.
  rewrite !Z.land_ones, (Z.mod_small _ _ SR), (Z.mod_small lo (2^32)) by lia.
  reflexivity.
Qed.

(* Match the parcel observations from HumaFetchChecker. The only width
   normalization is the fetch word's 32-bit projection. *)
Definition fetched_word raw :=
  rd w_io_fetch_0_data = bv 16 (bitSlice (raw mod 2^32) 0 16) /\
  rd w_io_fetch_1_data = bv 16 (bitSlice (raw mod 2^32) 16 32).

Theorem fetch_word raw :
  fetched_word raw -> rd w_encoding = bv 32 (raw mod 2^32).
Proof.
  intros [L H]. set (w := raw mod 2^32) in *.
  assert (R : 0 <= w < 2^32) by (apply Z.mod_pos_bound; easy).
  rewrite bitSlice_alt in L, H by lia. unfold bitSlice' in L, H.
  change (rd w_io_fetch_0_data = bv 16 ((w / 1) mod 2^16)) in L.
  rewrite Z.div_1_r in L.
  change (rd w_io_fetch_1_data = bv 16 ((w / 2^16) mod 2^16)) in H.
  assert (Hr : 0 <= w / 2^16 < 2^16).
  { split; [apply Z.div_pos|apply Z.div_lt_upper_bound]; lia. }
  rewrite (Z.mod_small _ _ Hr) in H.
  rewrite (fetch_encoding _ _ L H (Z.mod_pos_bound w (2^16) ltac:(easy)) Hr).
  rewrite <- Z.shiftr_div_pow2, <- Z.ldiff_ones_r, <- Z.land_ones by easy.
  now rewrite Z.lor_ldiff_and.
Qed.

Theorem decode_rs1_fetch raw v :
  fetched_word raw -> active (rd w_io_commit_readRs1) = true ->
  rd w_io_commit_rs1Addr = Sret v ->
  rd w_io_commit_rs1Addr = bv 5 (bitSlice (raw mod 2^32) 15 20).
Proof.
  intros F R E. exact (decode_rs1_word _ _ _ _ _ settled _ _ R
    (fetch_word _ F) (Z.mod_pos_bound raw (2^32) ltac:(easy)) E).
Qed.
Theorem decode_rs2_fetch raw v :
  fetched_word raw -> active (rd w_io_commit_readRs2) = true ->
  rd w_io_commit_rs2Addr = Sret v ->
  rd w_io_commit_rs2Addr = bv 5 (bitSlice (raw mod 2^32) 20 25).
Proof.
  intros F R E. exact (decode_rs2_word _ _ _ _ _ settled _ _ R
    (fetch_word _ F) (Z.mod_pos_bound raw (2^32) ltac:(easy)) E).
Qed.
End Encode.
