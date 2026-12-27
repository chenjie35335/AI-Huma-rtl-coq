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
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqView HumaDutMatchFtqLatch
  HumaDutMatchFtqLogic HumaDutMatchFtqMask HumaDutStqPack HumaDutLoadCore.
Import MatchFtq MatchFtqView MatchFtqLatch MatchFtqBus MatchFtqMask.
Module MatchFtqEdge.
Local Opaque array.
Lemma invert_bit x w i : 0<=i<w ->
  Z.testbit (2^w-1-x) i = negb (Z.testbit x i).
Proof.
  intro I. rewrite <- Z.mod_pow2_bits_low with (n:=w) by lia.
  replace (2^w-1-x) with (Z.lnot x + 1*2^w) by (unfold Z.lnot;lia).
  rewrite Z.mod_add, Z.mod_pow2_bits_low,Z.lnot_spec by (try apply Z.pow_nonzero;lia). reflexivity.
Qed.
Lemma width_multiple n : exists k, width n = k*447.
Proof.
  induction n;cbn [width]. exists 1. reflexivity.
  destruct IHn as [k E]. exists (k+k). lia.
Qed.
Lemma copy_bit n x j i : 0<=i<447 -> 0<=i+j*447<width n ->
  Z.testbit (copies x n) (i+j*447) = Z.testbit x i.
Proof.
  revert j. induction n;cbn [width copies];intros j I B.
  - replace (i+j*447) with i by lia. reflexivity.
  - unfold LoadLogic.parts. rewrite Z.lor_spec.
    destruct (Z_lt_ge_dec (i+j*447) (width n)).
    + rewrite Z.shiftl_spec_low,Z.mod_pow2_bits_low by lia. exact (IHn j I ltac:(lia)).
    + rewrite Z.shiftl_spec,(Z.mod_pow2_bits_high _ _ (i+j*447)),orb_false_r,Z.mod_pow2_bits_low by lia.
      destruct (width_multiple n) as [k E].
      replace (i+j*447-width n) with (i+(j-k)*447) by lia. apply IHn;lia.
Qed.
Lemma mask_bit t q i : 0<=t<64 -> 0<=q<64 -> 0<=i<447 ->
  Z.testbit (Z.shiftl (Z.ones 447) (start t)) (i+start q) = (q =? t).
Proof.
  intros T Q I. unfold start. destruct (q =? t) eqn:B.
  - apply Z.eqb_eq in B. rewrite Z.shiftl_spec,Z.ones_spec_low by lia. reflexivity.
  - apply Z.eqb_neq in B. destruct (Z_lt_ge_dec q t).
    + rewrite Z.shiftl_spec,Z.ones_spec_high by lia. reflexivity.
    + rewrite Z.shiftl_spec_low by lia. reflexivity.
Qed.
Definition writes st q := enabled st && (q =? tail st).
Definition incoming st l := bitSlice (payload st) (130+32*l) (130+32*l+32).
Lemma old_bit st q l i : 0<=q<64 -> 0<=l<8 -> 0<=i<32 ->
  Z.testbit (StqPack.pack st array) (i+130+32*l+start q) = Z.testbit (leaf st q l) i.
Proof.
  intros Q L I.
  pose proof (proj1 (forallb_forall _ _) (fields _ Q) (Z.to_nat l)
    (proj2 (in_seq 8 0 (Z.to_nat l)) ltac:(lia))) as A.
  cbv beta in A. rewrite Z2Nat.id in A by lia. unfold field_at in A.
  destruct (StqPack.at_offset array (130+32*l+start q)) as [[k w]|] eqn:E;[|discriminate].
  rewrite andb_true_iff,!Z.eqb_eq in A. destruct A as [-> ->].
  destruct (leaf_bits st _ _ _ _ registers E) as [_ [_ B]].
  unfold leaf. rewrite Z.mod_pow2_bits_low by lia. rewrite <- (B _ I). f_equal. lia.
Qed.
Lemma update_bit d st q l i : observed d st -> 0<=q<64 -> 0<=l<8 -> 0<=i<32 ->
  Z.testbit (data st) (i+130+32*l+start q) =
  if writes st q then Z.testbit (payload st) (i+130+32*l) else Z.testbit (leaf st q l) i.
Proof.
  intros H Q L I. destruct (shape _ _ H) as [T M].
  assert (R:0<=i+130+32*l+start q<28608) by (unfold start;lia).
  unfold data,writes. destruct (enabled st);[|now apply old_bit].
  unfold updated. rewrite Z.lor_spec,!Z.land_spec,invert_bit by lia.
  rewrite M,(mask_bit _ _ (i+130+32*l) T Q ltac:(lia)),(old_bit _ _ _ _ Q L I).
  rewrite (copy_bit 6 _ (63-q) (i+130+32*l) ltac:(lia) R). destruct (q =? tail st);cbn [andb orb negb];now rewrite ?orb_false_r.
Qed.
Lemma cut x a i : 0<=a -> 0<=i<32 ->
  Z.testbit (bitSlice x a (a+32)) i = Z.testbit x (i+a).
Proof.
  intros A I. rewrite bitSlice_alt by lia. unfold bitSlice'.
  replace (a+32-a) with 32 by lia. rewrite <- Z.shiftr_div_pow2 by lia.
  rewrite Z.mod_pow2_bits_low, Z.shiftr_spec by lia. reflexivity.
Qed.
Lemma next d st q l : observed d st -> 0<=q<64 -> 0<=l<8 ->
  next_word st q l = if writes st q then incoming st l else leaf st q l.
Proof.
  intros H Q L.
  pose proof (proj1 (good_tap d st H 32 (update q l) ltac:(lia) (proj1 (proj2 (proj2 (checked q l Q L)))))) as A.
  change (0<=next_word st q l<2^32) in A.
  assert (B : 0<=(if writes st q then incoming st l else leaf st q l)<2^32).
  { destruct (writes st q);[unfold incoming;rewrite bitSlice_alt by lia;unfold bitSlice'|unfold leaf];
    try replace (130+32*l+32-(130+32*l)) with 32 by lia;apply Z.mod_pos_bound;lia. }
  apply Z.bits_inj. intro i. destruct (Z_lt_ge_dec i 0);[now rewrite !Z.testbit_neg_r by lia|].
  destruct (Z_lt_ge_dec i 32).
  - unfold next_word,update,pick. cbn [key offset]. rewrite (bus _ _ H),cut by (unfold address,start;lia).
    replace (i+address q l) with (i+130+32*l+start q) by (unfold address;lia).
    rewrite (update_bit d _ _ _ i H Q L ltac:(lia)). destruct (writes st q);[|reflexivity].
    unfold incoming. rewrite cut by lia. f_equal. lia.
  - rewrite <- (Z.mod_small _ _ A), <- (Z.mod_small _ _ B). now rewrite !Z.mod_pow2_bits_high by lia.
Qed.
Theorem edge start0 env snapshots j q l :
  DutTrace.legal start0 env snapshots (S j) -> 0<=q<64 -> 0<=l<8 ->
  let prev := fst (snapshots j) in
  leaf (fst (snapshots (S j))) q l = if writes prev q then incoming prev l else leaf prev q l.
Proof.
  intros L Q N prev. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  rewrite (MatchFtqLatch.edge _ _ _ _ _ _ L Q N). exact (next _ _ _ _ H Q N).
Qed.
End MatchFtqEdge.
