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
From Huma Require Import HumaDutNpcDeepJalIqFields HumaDutNpcDeepFormats HumaDutNpcNextDirect HumaDutStatusBits HumaDutNpcNextField
 HumaDutArb HumaDutArbGate HumaDutNpcDeepIqBranch HumaDutNpc HumaDutCsrIrq HumaDutExMulMask.
Import ReadZero NpcDeepJalIqFields.
From Huma Require Import HumaDutNpcDeepJalIqPins HumaDutWbRobMask.
Import NpcDeepJalIqPins.
From Huma Require Import HumaDutNpcDeepJalIqCircuit.
Import NpcDeepJalIqCircuit.
From Huma Require Import HumaDutNpcDeepJalIqOffset HumaDutNpcDeepJalIqOrigin
 HumaDutNpcDeepJalIqTrace HumaDutNpcDeepJalIqGroup HumaDutMatchFront HumaDutWalkNextIqOrigin HumaDutWbRobRetained
 HumaDutNpcDeepJalPdControl HumaDutNpcDeepJalPdKind HumaDutNpcDeepJalPdVote HumaDutNpcDeepJalPdTarget HumaDutNpcDeepJalPdFirst
 HumaDutNpcDeepJalFifoBase HumaDutNpcDeepJalPath HumaDutNpcDeepJalFront HumaDutNpcDeepPickAssignment HumaDutRobDoneExecute
 HumaDutRobDoneEnqueue HumaDutGprOriginMatch HumaDutMatchExtract HumaDutMatchSource HumaDutStq HumaDutMatchDecodeBus.
Import MatchFront NpcDeepJalIqOrigin.
From Huma Require Import HumaDutNpcDeepJalIqClass HumaDutNpcDeepJalPdVector HumaDutReadRoute
 HumaDutNpcNextCond HumaDutRobDoneGrant HumaDutReclaim.
From Huma Require Import HumaDutNpcDeepJalFifoMux HumaDutNpcDeepJalFifoTrace HumaDutNpcDeepJalFifoBits HumaDutNpcDeepJalFifoEdge
 HumaDutPclenFifoRead HumaDutMatchHold HumaDutPclenFifoBus HumaDutPclenFifoData HumaDutFrontValidPins.
Module NpcDeepJalIqForward.
Import NpcDeepJalFifoMux.
Definition delivered i:=nth (Z.to_nat i) [173328;173345;173362;173378;173394;173411;173428;173444] 0.
Definition src i:=Tap 160399 617 (Some (264+i)) 105 690.
Lemma layout : NpcDeepJalFifoBits.layout 265 16 (Some (Tap 160399 617 (Some 256) 105 690)).
Proof.
 intros q Q. replace q with (Z.of_nat (Z.to_nat q)) by lia. remember (Z.to_nat q) as n.
 do 8 (destruct n;[vm_compute;reflexivity|]);lia.
Qed.
Lemma wires i:0<=i<8 -> proper 1 (src i) /\ proper 1 (fifo (273+i)) /\
 row_at cells 124 (Z.to_nat (293+4*i))=Some (assignment (delivered i) 1
 (VExprCond (node 158769) (tap_expr 1 (src i)) (tap_expr 1 (fifo (273+i))))) /\
 row_at cells 129 (Z.to_nat (827+4*i))=Some (assignment (173474+i) 1
 (la (node 158776) (node (delivered i)))).
Proof.
 intros Q. replace i with (Z.of_nat (Z.to_nat i)) by lia. remember (Z.to_nat i) as n.
 do 8 (destruct n;[vm_compute;repeat constructor;discriminate|]);lia.
Qed.
Lemma accepted init env s j u i :
 DutTrace.legal init env s j -> 0<=i<8 -> transfer s j=Sent u ->
 word (cycle s j) (delivered i)=StqWrite.cut (word (cycle s u) 160399) (264+i) 1.
Proof.
 intros L B T. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
 destruct (wires i B) as (A&P&C&_).
 pose proof (MatchFtqBus.same d (cycle s j) _ _ _ (LoadLogic.mux d (cycle s j) H _ _ _ _ _ _ _ _ _ _ C ltac:(lia)
  (tap_bit d (cycle s j) H 158769 122 240 ltac:(vm_compute;auto))
  (good_tap d (cycle s j) H 1 _ ltac:(lia) A) (good_tap d (cycle s j) H 1 _ ltac:(lia) P))) as E.
 rewrite E. unfold transfer in T. destruct (flag (cycle s j) 158769);[inversion T;reflexivity|].
 destruct (PclenFifoRead.read d (cycle s j) H U) as [Q R].
 change (StqWrite.cut (word (cycle s j) 173307) (273+i) 1=StqWrite.cut (word (cycle s u) 160399) (264+i) 1).
 rewrite R. pose proof (NpcDeepJalFifoEdge.sent init env s j (PclenFifoRead.head (cycle s j)) u 265 16 _
    L Q ltac:(lia) ltac:(lia) ltac:(lia) layout T) as M.
 change (StqWrite.cut (PclenFifoRead.entry (cycle s j) (PclenFifoRead.head (cycle s j))) 265 16=StqWrite.cut (word (cycle s u) 160399) 256 16) in M.
 replace (273+i) with (265+(8+i)) by lia. replace (264+i) with (256+(8+i)) by lia.
 pose proof (f_equal (fun z=>MatchExtract.cut z (8+i) 1) M) as G.
 exact (eq_trans (eq_sym (MatchExtract.nested (PclenFifoRead.entry (cycle s j) (PclenFifoRead.head (cycle s j))) 265 16 (8+i) 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)))
   (eq_trans G (MatchExtract.nested (word (cycle s u) 160399) 256 16 (8+i) 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)))).
Qed.
Lemma direction init env s j u i : DutTrace.legal init env s j -> 0<=i<8 -> transfer s j=Sent u ->
 word (cycle s j) (first i)=word (cycle s u) (277467-3*i).
Proof.
 intros L B T. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (certificate _ B) as (A&_&C&D&_).
 pose proof (LoadLogic.mux d (cycle s j) H _ _ _ _ _ _ _ _ _ _ D ltac:(lia)
    (tap_bit d (cycle s j) H 158769 122 240 ltac:(vm_compute;auto)) (good_tap d (cycle s j) H 1 _ ltac:(lia) C)
    (good_tap d (cycle s j) H 1 _ ltac:(lia) A)) as E.
 exact (eq_trans (MatchFtqBus.same _ _ _ _ _ E) (proj1 (NpcDeepJalFifoTrace.sent _ _ _ _ _ _ L B T))).
Qed.
End NpcDeepJalIqForward.
