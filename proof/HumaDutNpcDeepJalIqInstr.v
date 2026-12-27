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
From Huma Require Import HumaDutPclenFifoRead HumaDutMatchHold HumaDutMatchFront HumaDutMatchDecodeBus HumaDutMatchExtract HumaDutStq
 HumaDutNpcDeepJalFifoBits HumaDutNpcDeepJalFifoEdge.
Import MatchFront.
Module NpcDeepJalIqInstr.
Definition fresh l:=nth (Z.to_nat l) [173329;173346;173363;173379;173395;173412;173429;173446] 0.
Definition stage l:=nth (Z.to_nat l) [173517;173527;173538;173548;173559;173569;173580;173590] 0.
Definition fetch l:=Tap 160399 617 (Some (32*l)) 105 690.
Definition stored_word l:=Tap 173307 1151 (Some (32*l)) 106 172.
Definition held l:=Tap (260469+l) 32 None 865 (Z.to_nat (1410+l)).
Lemma layout : NpcDeepJalFifoBits.layout 0 256 (Some (Tap 160399 617 (Some 0) 105 690)).
Proof.
 intros q Q. replace q with (Z.of_nat (Z.to_nat q)) by lia. remember (Z.to_nat q) as n.
 do 8 (destruct n;[vm_compute;reflexivity|]);lia.
Qed.
Lemma wires l:0<=l<8 -> proper 32 (fetch l) /\ proper 32 (stored_word l) /\ proper 32 (held l) /\
 row_at cells 124 (Z.to_nat (294+4*l))=Some (assignment (fresh l) 32
 (VExprCond (node 158769) (tap_expr 32 (fetch l)) (tap_expr 32 (stored_word l)))) /\
 row_at cells 129 (Z.to_nat (828+4*l))=Some (assignment (stage l) 32
 (VExprCond (node 158741) (node (fresh l)) (node (260469+l)))).
Proof.
 intros Q. replace l with (Z.of_nat (Z.to_nat l)) by lia. remember (Z.to_nat l) as n.
 do 8 (destruct n;[vm_compute;repeat constructor;discriminate|]);lia.
Qed.
Definition instruction st l:=StqWrite.cut (word st 160399) (32*l) 32.
Lemma selected d st l:observed d st -> 0<=l<8 ->
 word st (stage l)=if MatchHold.ready st then
   (if flag st 158769 then instruction st l else StqWrite.cut (word st 173307) (32*l) 32)
   else word st (260469+l).
Proof.
 intros H Q. destruct (wires _ Q) as (A&B&C&D&F).
 pose proof (LoadLogic.mux d st H _ _ _ _ _ _ _ _ _ _ D ltac:(lia)
    (tap_bit d st H 158769 122 240 ltac:(vm_compute;auto))
    (good_tap d st H 32 _ ltac:(lia) A) (good_tap d st H 32 _ ltac:(lia) B)) as E.
 exact (MatchFtqBus.same d st _ _ _ (LoadLogic.mux d st H _ _ _ _ _ _ _ _ _ _ F ltac:(lia)
    (tap_bit d st H 158741 57 316 ltac:(vm_compute;auto)) E (good_tap d st H 32 _ ltac:(lia) C))).
Qed.
Lemma accepted init env s j u l :
 DutTrace.legal init env s j -> 0<=l<8 -> transfer s j=Sent u ->
 MatchHold.ready (cycle s j)=true -> word (cycle s j) (stage l)=instruction (cycle s u) l.
Proof.
 intros L B T V. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
 rewrite (selected d (cycle s j) _ H B),V. unfold transfer in T.
 destruct (flag (cycle s j) 158769);[inversion T;reflexivity|].
 destruct (PclenFifoRead.read d (cycle s j) H U) as [Q R]. rewrite R.
 pose proof (NpcDeepJalFifoEdge.sent init env s j (PclenFifoRead.head (cycle s j)) u 0 256 _
    L Q ltac:(lia) ltac:(lia) ltac:(lia) layout T) as M.
 pose proof (f_equal (fun z=>MatchExtract.cut z (32*l) 32) M) as G.
 exact (eq_trans (eq_sym (MatchExtract.nested (PclenFifoRead.entry (cycle s j) (PclenFifoRead.head (cycle s j))) 0 256 (32*l) 32 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)))
   (eq_trans G (MatchExtract.nested (word (cycle s u) 160399) 0 256 (32*l) 32 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)))).
Qed.
End NpcDeepJalIqInstr.
