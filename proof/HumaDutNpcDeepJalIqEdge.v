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
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWalkNextIqArray.
Import MatchFtqBus WalkIq.
From Huma Require Import HumaDutWalkNextIqMask HumaDutStqPack.
From Huma Require Import HumaDutWalkNextIqRead HumaDutArbBus HumaDutLoadCore HumaDutStqWrite HumaDutWalkNextIqFlat.
Import ArbBus LoadLogic.
From Huma Require Import HumaDutNpcDeepJalIqRead HumaDutNpcDeepJalIqMask HumaDutNpcDeepJalIqGroup HumaDutNpcDeepJalIqFan.
From Huma Require Import HumaDutNpcDeepJalIqBus HumaDutMatchFtqEdge HumaDutStq HumaDutWalkNextIqStep HumaDutWalkNextIqOrigin.
Import NpcDeepJalIqBus NpcDeepJalIqMask NpcDeepJalIqGroup NpcDeepJalIqFan NpcDeepJalIqRead.
Module NpcDeepJalIqEdge.
Local Opaque array.
Definition lane q := nth (Z.to_nat q) [0;7;8;9;10;11;12;13;14;15;1;2;3;4;5;6] 0.
Definition cell_of q := Tap (260592+lane q) 617 None 866 (Z.to_nat (29+lane q)).
Definition next q := Tap 329506 9872 (Some (start q)) 521 130.
Lemma regs q : 0<=q<16 -> field array (start q) 617 = Some (Some (cell_of q)) /\ Capture.ff 617 (cell_of q) (next q).
Proof.
 intro X. assert (K:q=Z.of_nat (Z.to_nat q)) by lia.
 rewrite K. remember (Z.to_nat q) as i. do 16 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia.
Qed.
Lemma bits_multiple n : exists k, bits n = k*617.
Proof.
  induction n;cbn [bits]. exists 1. reflexivity.
  destruct IHn as [k E]. exists (k+k). lia.
Qed.
Lemma copy_bit n x j i : 0<=i<617 -> 0<=i+j*617<bits n ->
  Z.testbit (repeat_bus x n) (i+j*617) = Z.testbit x i.
Proof.
  revert j. induction n;cbn [bits repeat_bus];intros j I B.
  - replace (i+j*617) with i by lia. reflexivity.
  - unfold LoadLogic.parts. rewrite Z.lor_spec.
    destruct (Z_lt_ge_dec (i+j*617) (bits n)).
    + rewrite Z.shiftl_spec_low,Z.mod_pow2_bits_low by lia. exact (IHn j I ltac:(lia)).
    + rewrite Z.shiftl_spec,(Z.mod_pow2_bits_high _ _ (i+j*617)),orb_false_r,Z.mod_pow2_bits_low by lia.
      destruct (bits_multiple n) as [k E].
      replace (i+j*617-bits n) with (i+(j-k)*617) by lia. apply IHn;lia.
Qed.

Definition writes st q := enabled st && (q =? tail st).
Definition group st q := if writes st q then source st else item st q.
Lemma mask_bit t q i : 0<=t<16 -> 0<=q<16 -> 0<=i<617 ->
  Z.testbit (Z.shiftl (Z.ones 617) (NpcDeepJalIqMask.start t)) (i+start q) = (q =? t).
Proof.
  intros T Q I. unfold start,NpcDeepJalIqMask.start. destruct (q =? t) eqn:B.
  - apply Z.eqb_eq in B. rewrite Z.shiftl_spec,Z.ones_spec_low by lia. reflexivity.
  - apply Z.eqb_neq in B. destruct (Z_lt_ge_dec q t).
    + rewrite Z.shiftl_spec,Z.ones_spec_high by lia. reflexivity.
    + rewrite Z.shiftl_spec_low by lia. reflexivity.
Qed.
Lemma old st q i : 0<=q<16 -> 0<=i<617 ->
  Z.testbit (val st array) (i+start q) = Z.testbit (item st q) i.
Proof.
  intros Q I. unfold item,start. rewrite Z.mod_pow2_bits_low,Z.shiftr_spec,Z.mod_pow2_bits_low by lia.
  reflexivity.
Qed.
Lemma written d st q i : observed d st -> 0<=q<16 -> 0<=i<617 ->
  Z.testbit (data st) (i+start q) = Z.testbit (group st q) i.
Proof.
  intros H Q I. destruct (NpcDeepJalIqMask.shape _ _ H) as [T M].
  assert (R:0<=i+start q<9872) by (unfold start;lia).
  unfold data,group,writes. destruct (enabled st);[|now apply old].
  unfold updated. rewrite Z.lor_spec,!Z.land_spec,MatchFtqEdge.invert_bit by lia.
  rewrite M.  rewrite (mask_bit _ _ _ T Q I),(old _ _ _ Q I).
  change (0<=i+start q<bits 4) in R. unfold start. rewrite (copy_bit 4 _ (15-q) i I R). destruct (q =? tail st);cbn [andb orb negb];now rewrite ?orb_false_r.
Qed.

Lemma edge init env s j q i : DutTrace.legal init env s (S j) -> 0<=q<16 -> 0<=i<617 ->
 Z.testbit (item (fst (s (S j))) q) i=Z.testbit (group (fst (s j)) q) i.
Proof.
 intros L Q I. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 destruct (Stq.on_trace _ _ _ _ L) as [d' [H' _]].
 pose proof (Capture.capture _ _ _ H U _ _ _ (proj2 (regs _ Q))) as A.
 pose proof (ArbBus.slice _ _ array (start q) 617 (Some (cell_of q)) H' registers ltac:(unfold start;lia) ltac:(lia)
   ltac:(rewrite total;unfold start;lia) (proj1 (regs _ Q))) as B.
 
 change (StqWrite.cut (val (fst(s(S j))) array) (start q) 617 = pick (fst(s(S j))) 617 (cell_of q)) in B.
 rewrite <- B in A. clear B. rename A into B.
 change (StqWrite.cut (val (fst(s(S j))) array) (start q) 617 = StqWrite.cut (word (fst(s j)) 329506) (start q) 617) in B.
 rewrite (bus d _ H) in B.
 rewrite <- (old _ _ _ Q I),<- (written d _ _ _ H Q I).
 unfold StqWrite.cut in B. rewrite !bitSlice_alt in B by (unfold start;lia).
 unfold bitSlice' in B. replace (start q+617-start q) with 617 in B by lia.
 rewrite <- !Z.shiftr_div_pow2 in B by (unfold start;lia).
 apply (f_equal (fun z=>Z.testbit z i)) in B.
 rewrite !Z.mod_pow2_bits_low,!Z.shiftr_spec in B by lia. exact B.
Qed.
End NpcDeepJalIqEdge.
