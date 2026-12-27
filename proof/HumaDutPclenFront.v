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
From Huma Require Import HumaDutPclenEdge HumaDutMatchFtqOrigin HumaDutMatchReplay.
Import MatchReplay MatchFtqOrigin.
From Huma Require Import HumaDutReadRoute HumaDutPclenOrigin.
Module PclenFront.
Definition live st := flag st 158741.
Definition bypass st := flag st 158769.
Definition fifo st l := bitSlice (word st 173307) (257+l) (257+l+1).
Definition held st l := bitSlice (word st 260477) l (l+1).
Definition feed st l := if live st then if bypass st then 0 else fifo st l else held st l.
Definition pin l := nth (Z.to_nat l) [173521;173531;173542;173552;173563;173573;173584;173594] 0.
Definition first l := nth (Z.to_nat l) [173330;173347;173364;173380;173396;173413;173430;173447] 0.
Definition rd_fifo l := Tap 173307 1151 (Some (257+l)) 106 172.
Definition rd_hold l := Tap 260477 8 (Some l) 865 1418.
Definition cert l :=
  proper 1 (rd_fifo l) /\ proper 1 (rd_hold l) /\
  row_at cells 124 (295 + 4*Z.to_nat l) = Some (assignment (first l) 1
    (VExprCond (node 158769) (RV.lit 1 0) (tap_expr 1 (rd_fifo l)))) /\
  row_at cells 129 (829 + 4*Z.to_nat l) = Some (assignment (pin l) 1
    (VExprCond (node 158741) (node (first l)) (tap_expr 1 (rd_hold l)))).
Lemma certificate l : 0<=l<8 -> cert l.
Proof.
  intro L. assert (X:l=Z.of_nat (Z.to_nat l)) by lia. rewrite X.
  remember (Z.to_nat l) as i. do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia.
Qed.
Lemma data_bit d st l : observed d st -> 0<=l<8 ->
  word st (pin l) = feed st l.
Proof.
  intros H L. destruct (certificate l L) as (A&B&C&D).
  assert (Zero:good d st 1 (RV.lit 1 0) 0) by (split;[lia|reflexivity]).
  pose proof (LoadLogic.mux d st H _ _ _ _ _ _ _ _ _ _ C ltac:(lia)
    (tap_bit d st H 158769 122 240 ltac:(vm_compute;auto))
    Zero
    (good_tap d st H 1 _ ltac:(lia) A)) as F.
  exact (same d st _ _ _ (LoadLogic.mux d st H _ _ _ _ _ _ _ _ _ _ D ltac:(lia)
    (tap_bit d st H 158741 57 316 ltac:(vm_compute;auto)) F
    (good_tap d st H 1 _ ltac:(lia) B))).
Qed.
Lemma assembled st l : 0<=l<8 ->
  Z.testbit (payload st) l = Z.testbit (word st (pin l)) 0.
Proof.
  intro L. assert (X:l=Z.of_nat (Z.to_nat l)) by lia. rewrite X.
  remember (Z.to_nat l) as i. unfold payload,parts.
  do 8 (destruct i;[
    repeat first [ rewrite Z.lor_spec | rewrite Z.shiftl_spec_low by lia
      | rewrite Z.shiftl_spec by lia | rewrite Z.mod_pow2_bits_high by lia
      | rewrite Z.mod_pow2_bits_low by lia | rewrite orb_false_r | rewrite orb_false_l ];
    reflexivity|]);lia.
Qed.
Lemma lane d st l : observed d st -> 0<=l<8 ->
  lane_bit (payload st) l = 0 <-> feed st l = 0.
Proof.
  intros H L. rewrite <- (data_bit _ _ _ H L).
  unfold lane_bit. rewrite <- (Z.bit0_mod (Z.shiftr _ _)),Z.shiftr_spec by lia.
  rewrite Z.add_0_l,assembled by lia.
  destruct (certificate l L) as (_&_&_&D).
  assert (V:located 129 (829 + 4*Z.to_nat l) (pin l) 1) by (unfold located;rewrite D;split;reflexivity).
  pose proof (proj1 (good_tap d st H 1 (Tap (pin l) 1 None 129 (829+4*Z.to_nat l))
    ltac:(lia) (conj V eq_refl))) as E.
  change (0<=word st (pin l)<2) in E.
  assert (word st (pin l)=0 \/ word st (pin l)=1) as [-> | ->] by lia;reflexivity.
Qed.
End PclenFront.
