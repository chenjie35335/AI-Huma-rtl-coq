From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutStqPack HumaDutLoadCore.
Import StqPack.
From Huma Require Import HumaDutMatchPort HumaDutPclenBank HumaDutNpc HumaDutMatchFtqRead HumaDutStq.
Import MatchPort PclenBank MatchFtqRead.
From Huma Require Import HumaDutPclenRead HumaDutStqUpdate HumaDutMatchFtqLatch.
From Huma Require Import HumaDutMatchFtqLogic HumaDutMatchFtqMask HumaDutLoadAddress HumaDutPclenLatch.
Import LoadLogic MatchFtqBus.
From Huma Require Import HumaDutMatchFtqEdge HumaDutPclenMask HumaDutPclenBus.
Import MatchFtqMask MatchFtqEdge PclenRead PclenLatch PclenBus.
Module PclenEdge.
Local Opaque array.
Lemma width_multiple n : exists k, width n = k*8.
Proof.
  induction n;cbn [width]. exists 1. reflexivity.
  destruct IHn as [k E]. exists (k+k). lia.
Qed.
Lemma copy_bit n x j i : 0<=i<8 -> 0<=i+j*8<width n ->
  Z.testbit (copies x n) (i+j*8) = Z.testbit x i.
Proof.
  revert j. induction n;cbn [width copies];intros j I B.
  - replace (i+j*8) with i by lia. reflexivity.
  - unfold LoadLogic.parts. rewrite Z.lor_spec.
    destruct (Z_lt_ge_dec (i+j*8) (width n)).
    + rewrite Z.shiftl_spec_low,Z.mod_pow2_bits_low by lia. exact (IHn j I ltac:(lia)).
    + rewrite Z.shiftl_spec,(Z.mod_pow2_bits_high _ _ (i+j*8)),orb_false_r,Z.mod_pow2_bits_low by lia.
      destruct (width_multiple n) as [k E].
      replace (i+j*8-width n) with (i+(j-k)*8) by lia. apply IHn;lia.
Qed.
Lemma mask_bit t q i : 0<=t<64 -> 0<=q<64 -> 0<=i<8 ->
  Z.testbit (Z.shiftl (Z.ones 8) (start t)) (i+start q) = (q =? t).
Proof.
  intros T Q I. unfold start. destruct (q =? t) eqn:B.
  - apply Z.eqb_eq in B. rewrite Z.shiftl_spec,Z.ones_spec_low by lia. reflexivity.
  - apply Z.eqb_neq in B. destruct (Z_lt_ge_dec q t).
    + rewrite Z.shiftl_spec,Z.ones_spec_high by lia. reflexivity.
    + rewrite Z.shiftl_spec_low by lia. reflexivity.
Qed.

Lemma old_bit st q i : 0<=q<64 -> 0<=i<8 ->
  Z.testbit (pack st array) (i+start q) = Z.testbit (row st q) i.
Proof.
  intros Q I. unfold row. rewrite Z.mod_pow2_bits_low by lia.
  exact (proj2 (proj2 (leaf_bits st _ _ _ _ registers (field _ Q))) _ I).
Qed.
Lemma update_bit d st q i : observed d st -> 0<=q<64 -> 0<=i<8 ->
  Z.testbit (data st) (i+start q) =
  if writes st q then Z.testbit (payload st) i else Z.testbit (row st q) i.
Proof.
  intros H Q I. destruct (PclenMask.shape _ _ H) as [T M].
  assert (R:0<=i+start q<512) by (unfold start;lia).
  unfold data,writes. destruct (enabled st);[|now apply old_bit].
  unfold updated,bitmap. rewrite Z.lor_spec,!Z.land_spec,invert_bit by lia.
  rewrite M,(mask_bit _ _ i T Q I),(old_bit _ _ _ Q I).
  rewrite (copy_bit 6 _ (63-q) i I R). destruct (q =? tail st);cbn [andb orb negb];now rewrite ?orb_false_r.
Qed.
Theorem edge seed env snapshots j q :
  DutTrace.legal seed env snapshots (S j) -> 0<=q<64 ->
  let prev := fst (snapshots j) in
  row (fst (snapshots (S j))) q = if writes prev q then payload prev else row prev q.
Proof.
  intros L Q prev. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  rewrite (PclenLatch.latch _ _ _ _ _ L Q). unfold PclenLatch.extract. rewrite (PclenBus.bus _ _ H).
  rewrite bitSlice_alt by (unfold start;lia). unfold bitSlice'.
  replace (start q+8-start q) with 8 by lia. rewrite <- Z.shiftr_div_pow2 by (unfold start;lia).
  apply Z.bits_inj. intro i. destruct (Z_lt_ge_dec i 0);[now rewrite !Z.testbit_neg_r by lia|].
  destruct (Z_lt_ge_dec i 8).
  - rewrite Z.mod_pow2_bits_low,Z.shiftr_spec by lia.
    rewrite (update_bit d _ _ i H Q ltac:(lia)). unfold prev. destruct (writes _ _);reflexivity.
  - assert (B:0<=(if writes prev q then payload prev else row prev q)<2^8).
    { destruct (writes prev q);[exact (proj1 (outputs d prev H 0 ltac:(vm_compute;reflexivity)))|].
      unfold row. apply Z.mod_pos_bound;lia. }
    rewrite <- (Z.mod_small _ _ B). now rewrite !Z.mod_pow2_bits_high by lia.
Qed.
End PclenEdge.
