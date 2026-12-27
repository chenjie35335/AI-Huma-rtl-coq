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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutExLoadMaskCore HumaDutExLoadTree HumaDutExLoadSteps HumaDutExLoadOrder
  HumaDutExLoadAudit HumaDutExLoadTimeline HumaDutExLoadLatest HumaDutExLoadLast
  HumaDutExLoadMux HumaDutExLoadPaths HumaDutExLoadResponse HumaDutExLoadPackets
  HumaDutExLoadFinal HumaDutExLoadQueue HumaDutExLoadObserver HumaDutExLoadWidth
  HumaDutExLoadArray HumaDutExLoadValue HumaStore.
From Huma Require Import HumaDutExLoadOrigin HumaDutExLoadFields HumaDutExLoadRetire HumaDutLoadHistory.
From Huma Require Import HumaDutMemReady HumaDutMemReadyFields HumaDutMemReadyLatest
  HumaDutMemReadyLoad HumaDutExLoadWitness HumaDutStq HumaDutContNextHistory.
From Huma Require Import HumaDutMemReadyReport HumaDutExLoadRob.
From Huma Require Import HumaDutMemReadyLatches HumaDutMemReadyIssued HumaDutMemReadyEnhanced
  HumaDutMemReadyDone HumaDutMemReadyPermit HumaDutMemReadyHistory HumaDutContNextGate HumaDutStqProtocol HumaDutLdEnable.
From Huma Require Import HumaDutMemReadyPayload HumaDutMemReadyResolved HumaDutMemReadyAll.
Module MemReadyFinal.
Definition slot (s:nat->IFF) j i :=
  let st:=fst (s j) in
  ContGate.rst st=true -> MemReadyDone.completed st i ->
  (StqProtocol.committing st i=true -> MemReadyPermit.accepted s j i ->
   MemReadyPermit.ready s j i) /\
  (LdEnable.valid st i=true -> MemReadyPayload.source s j i).
Theorem on_trace start env s j :
  DutTrace.legal start env s j ->
  let st:=fst (s j) in
  (forall u, (u<16)%nat -> DutTrace.guarded st (MemReady.port u)) <->
  (forall i, (i<8)%nat -> slot s j i).
Proof.
  intros L st. unfold st. rewrite (MemReadyResolved.on_trace _ _ _ _ L).
  split;intros A i I R C;destruct (A i I R C) as [P K];split;[exact P| |exact P|];intro T.
  - exact (proj1 (MemReadyPayload.agree _ _ _ _ i L) (K T)).
  - exact (proj2 (MemReadyPayload.agree _ _ _ _ i L) (K T)).
Qed.
Theorem equivalent start env s j :
  DutTrace.legal start env s j ->
  (forall i, (i<8)%nat -> MemReadyAll.slot (fst (s j)) i) <->
  (forall i, (i<8)%nat -> slot s j i).
Proof.
  intro L. rewrite <- (MemReadyAll.on_trace _ _ _ _ L). exact (on_trace _ _ _ _ L).
Qed.
End MemReadyFinal.
