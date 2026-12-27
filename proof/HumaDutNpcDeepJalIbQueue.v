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
From Huma Require Import HumaDutNpcDeepJalIqStop HumaDutNpcDeepJalIqKeep.
Import NpcDeepJalIqStop NpcDeepJalIqKeep.
From Huma Require Import HumaDutNpcDeepJalIqHeld HumaDutNpcDeepJalIqInstr HumaDutMatchFtqEdge HumaDutMatchFtqMask.
From Huma Require Import HumaDutNpcDeepJalIbFire HumaDutMatchPipe HumaDutMatchLatch HumaDutMatchPipeEdge.
Import ExMulMask.
From Huma Require Import HumaDutNpcDeepJalIbEntry HumaDutRobFlags HumaDutWbRobReflect.
Import NpcDeepJalIbFire NpcDeepJalIbEntry WbRobReflect.
From Huma Require Import HumaDutNpcDeepJalIbMux.
Import NpcDeepJalIbMux.
From Huma Require Import HumaDutNpcDeepJalIbTable HumaDutNpcDeepJalIbSelected HumaDutNpcDeepJalIbArray HumaDutNpcDeepJalIbRead.
Import NpcDeepJalIbTable NpcDeepJalIbSelected.
From Huma Require Import HumaDutNpcDeepJalIbLayout HumaDutNpcDeepJalIbBank.
Import NpcDeepJalIbLayout NpcDeepJalIbBank.
From Huma Require Import HumaDutNpcDeepJalIbEdge.
Import NpcDeepJalIbEdge MatchDecodeBus.
Module NpcDeepJalIbQueue.
Definition bypass st:=flag st 127735.
Definition position st i:=Z.to_nat (NpcDeepJalIbRead.head st i).
Definition send st i:=MatchPipe.projection (word st (port i)) 11 4.
Lemma connected i:(i<8)%nat ->
 row_at cells 391 (825+i)=Some (assignment (queue_key i) 43
 (VExprCond (node 127735) (node (port (64+i)%nat)) (node (NpcDeepJalIbRead.source i)))) /\
 atwidth (top (route (64+i)%nat)) 43 /\ located 109 (938+i) (NpcDeepJalIbRead.source i) 43.
Proof. do 8 (destruct i;[vm_compute;repeat split;reflexivity|]);lia. Qed.
Lemma factor d st k a b p n q m r t:observed d st ->
 row_at cells p n=Some (assignment k 43 (VExprCond (node 127735) (node a) (node b))) ->
 located q m a 43 -> located r t b 43 ->
 word st k=if flag st 127735 then word st a else word st b.
Proof.
 intros H T A B. exact (MatchFtqBus.same _ _ _ _ _ (mux _ _ H _ _ _ _ _ _ _ _ _ _ T ltac:(lia)
  (tap_bit _ _ H 127735 13 412 ltac:(vm_compute;auto))
  (PhysicalPc.get _ _ H a 43 q m A) (PhysicalPc.get _ _ H b 43 r t B))).
Qed.
Lemma issue d st i: observed d st -> routed d st -> (i<8)%nat ->
 (position st i<64)%nat /\ queued st i=if bypass st then send st (64+i)%nat else NpcDeepJalIbEdge.row st (position st i).
Proof.
 intros H R I. destruct (connected i I) as (T&A&B).
 destruct (NpcDeepJalIbRead.read _ _ H _ R I) as [Q Y].
 pose proof (factor _ _ (queue_key i) (port (64+i)%nat) (NpcDeepJalIbRead.source i)
   391 (825+i) (ReadZero.page (top (route (64+i)%nat))) (idx (top (route (64+i)%nat))) 109 (938+i) H T A B) as W.
 unfold position. split;[lia|]. unfold queued,bypass. rewrite W,Y.
 destruct (flag _ _);[reflexivity|exact (fetched _ _ Q)].
Qed.
Fixpoint last (s:nat->IFF) j i:=match j with
 | O=>None
 | S t=>if writes (cycle s t) i then Some t else last s t i end.
Definition origin s j i:=
 let st:=cycle s j in
 if bypass st then Some (j,(64+i)%nat)
 else let q:=position st i in option_map (fun t=>(t,q)) (last s j q).
Lemma history init env s j i h : DutTrace.legal init env s j -> (i<64)%nat ->
 last s j i=Some h -> (h<j)%nat /\ NpcDeepJalIbEdge.row (cycle s j) i=send (cycle s h) i.
Proof.
 induction j as [|j IH];[intros _ _ X;discriminate|].
 intros L I. cbn [last]. rewrite (step _ _ _ _ _ L I).
 destruct (writes _ _).
 - intro X. inversion X;subst. split;[lia|reflexivity].
 - intro X. destruct (IH (DutEdge.previous _ _ _ _ L) I X);auto with arith.
Qed.
Theorem recovered init env s j i h q : DutTrace.legal init env s j -> (i<8)%nat ->
 origin s j i=Some (h,q) -> (h<=j)%nat /\ (q<72)%nat /\ queued (cycle s j) i=send (cycle s h) q.
Proof.
 intros L I. destruct (Stq.on_trace _ _ _ _ L) as [d [H R]].
 destruct (issue d (cycle s j) _ H R I) as [B X].
 unfold origin. cbv zeta. rewrite X. destruct (bypass _).
 - intro E. inversion E. split;[lia|split;[lia|reflexivity]].
 - destruct (last _ _ _) eqn:M;[|discriminate]. intro E. inversion E;subst.
   destruct (history _ _ _ _ _ _ L B M) as [Y Z]. split;[lia|split;[lia|exact Z]].
Qed.
End NpcDeepJalIbQueue.
