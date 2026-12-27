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
From Huma Require Import HumaDutMatchFtqLogic HumaDutMatchFtqEdge.
Import LoadLogic MatchFtqBus.
From Huma Require Import HumaDutArbBus HumaDutStqWrite.
Import ArbBus.
From Huma Require Import HumaDutPclenFifoData.
Import PclenFifoData.
From Huma Require Import HumaDutPclenFifoRead HumaDutPclenFifoMask.
Import PclenFifoRead PclenFifoMask.
From Huma Require Import HumaDutStq HumaDutNpc HumaDutPclenRead HumaDutPclenFifoBus HumaDutPclenFront HumaDutPclenHold HumaDutMatchFtqRead HumaDutMatchReplay.
Import PclenFifoBus MatchReplay.

From Huma Require Import HumaDutPclenFifoEdge HumaDutMatchFront HumaDutMatchF2B HumaDutMatchF2BEdge
 HumaDutMatchF2BRead HumaDutMatchF2BMask HumaDutMatchHold HumaDutMatchSource HumaDutNpcDeepJalWriteBus
 HumaDutNpcDeepJalWriteHistory HumaDutNpcDeepJalWritePc.

From Huma Require Import HumaDutNpcDeepJalFifoBits HumaDutNpcDeepJalFifoEdge.
Module NpcDeepJalFifoMux.
Import NpcDeepJalFifoBits NpcDeepJalWriteBus.
Definition pin l:=nth (Z.to_nat l) [173520;173530;173541;173551;173562;173572;173583;173593] 0.
Definition first l:=nth (Z.to_nat l) [173333;173349;173366;173382;173398;173415;173432;173449] 0.
Definition fifo a:=Tap 173307 1151 (Some a) 106 172.
Definition held l:=Tap 260496 8 (Some l) 865 1437.
Definition cert l:=
 proper 1 (fifo (281+l)) /\ proper 1 (held l) /\ proper 1 (corrected l) /\
 row_at cells 323 (nth (Z.to_nat l) [652;648;646;644;642;640;638;636]%nat 0%nat)=Some
   (assignment (first l) 1 (VExprCond (node 158769) (tap_expr 1 (corrected l)) (tap_expr 1 (fifo (281+l))))) /\
 row_at cells 327 (nth (Z.to_nat l) [22;17;15;13;11;9;7;5]%nat 0%nat)=Some
   (assignment (pin l) 1 (VExprCond (node 158741) (node (first l)) (tap_expr 1 (held l)))).
Lemma certificate l : 0<=l<8 -> cert l.
Proof.
  intro L. assert (X:l=Z.of_nat (Z.to_nat l)) by lia. rewrite X.
  remember (Z.to_nat l) as i. do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia.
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
Definition selected st l:=if flag st 158769 then word st (277467-3*l)
 else StqWrite.cut (word st 173307) (281+l) 1.
Definition target st:=if flag st 158769 then word st 277363 else StqWrite.cut (word st 173307) 1119 32.
Lemma direction d st l : observed d st -> 0<=l<8 ->
 Z.testbit (payload st) l=if MatchHold.ready st then Z.testbit (selected st l) 0
   else Z.testbit (word st 260496) l.
Proof.
 intros H L. rewrite assembled by lia. destruct (certificate _ L) as (A&B&C&D&F).
 pose proof (LoadLogic.mux d st H _ _ _ _ _ _ _ _ _ _ D ltac:(lia)
    (tap_bit d st H 158769 122 240 ltac:(vm_compute;auto)) (good_tap d st H 1 _ ltac:(lia) C)
    (good_tap d st H 1 _ ltac:(lia) A)) as E.
 pose proof (same d st _ _ _ (LoadLogic.mux d st H _ _ _ _ _ _ _ _ _ _ F ltac:(lia)
    (tap_bit d st H 158741 57 316 ltac:(vm_compute;auto)) E
    (good_tap d st H 1 _ ltac:(lia) B))) as M.
 change (word st (pin l)=if MatchHold.ready st then selected st l else StqWrite.cut (word st 260496) l 1) in M.
 rewrite M. destruct (MatchHold.ready st);[reflexivity|]. rewrite PclenFifoBus.cut by lia.
 now rewrite Z.add_0_l.
Qed.
Lemma address d st : observed d st ->
 word st 173600=if MatchHold.ready st then target st else word st 260478.
Proof.
 intro H.
 pose proof (LoadLogic.mux d st H 173465 360 179 32 158769 (node 277363) (tap_expr 32 (fifo 1119)) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit d st H 158769 122 240 ltac:(vm_compute;auto))
    (PhysicalPc.get d st H 277363 32 359 174 ltac:(vm_compute;auto))
    (good_tap d st H 32 (fifo 1119) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate))) as E.
 exact (same d st _ _ _ (LoadLogic.mux d st H 173600 361 16 32 158741 (node 173465) (node 260478) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit d st H 158741 57 316 ltac:(vm_compute;auto)) E
    (PhysicalPc.get d st H 260478 32 865 1419 ltac:(vm_compute;auto)))).
Qed.
End NpcDeepJalFifoMux.
