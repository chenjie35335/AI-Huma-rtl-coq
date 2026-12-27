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
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutWbRob HumaDutWbRobEdge HumaDutRobDoneIndex
 HumaDutRobDonePhysical HumaDutRobDonePort HumaDutRobDoneCursor HumaDutRobDoneBase HumaDutPriority
 HumaDutSqNextFields HumaDutSqNextEntries.
From Huma Require Import HumaDutWbRobRetained HumaDutWbRobTagTrace.
From Huma Require Import HumaDutWbRobHistory HumaDutArbWriter HumaDutArbHistory.
From Huma Require Import HumaDutWbRobCommit HumaDutWbRobValue.
From Huma Require Import HumaDutWbRobReply.
From Huma Require Import HumaDutWbRobExclusive.
From Huma Require Import HumaDutWbRobOrigin HumaDutWbRobPacket HumaDutWbRobAlloc
 HumaDutMatchDispatch HumaDutMatchMux HumaDutMatchPath HumaDutMatchRoutes.
From Huma Require Import HumaDutWbRobOwner.
From Huma Require Import HumaDutWbRobLatest HumaDutWbRobSource HumaDutWbRobIngress HumaDutRobDoneBank
 HumaDutRobDoneEnqueue HumaDutRobDoneAllocation HumaDutRobDoneDispatch HumaDutRobDoneRetention.
From Huma Require Import HumaDutWbRobEnqueue HumaDutRobDoneProgress HumaDutRobDoneCapacity
 HumaDutRobDoneOccupancy.
From Huma Require Import HumaDutWbRobResident.
From Huma Require Import HumaDutWbRobOwned HumaDutRobDoneHistory HumaDutRobDoneRecovery.
From Huma Require Import HumaDutWbRobGeneration.
From Huma Require Import HumaDutWbRobFinal.
From Huma Require Import HumaDutWbRobNonzero HumaDutWbRobExpected HumaDutWbRobCapture
 HumaDutWbRobTransition HumaDutRobDoneIndex HumaDutCsrIrq.
Module WbRobExecution.
Import WbRob WbRobEdge WbRobRetained WbRobOrigin WbRobPacket WbRobExclusive WbRobOwner WbRobLatest WbRobEnqueue WbRobOwned WbRobNonzero WbRobTransition.
Definition mask (snapshots:nat->IFF) t m :=
  WbRobExpected.mask (fst (snapshots (S t))) (WbRobEnqueue.lane m).
Definition expects snapshots t m := Z.testbit (mask snapshots t m) 0 = true.
Lemma seeded start env snapshots k n t m :
  DutTrace.legal start env snapshots k -> (n<128)%nat ->
  allocated_lane snapshots k n t m -> recorded_tag (fst (snapshots k)) n <> 0 ->
  RobIndex.phy_pending (fst (snapshots (S (S t)))) n = mask snapshots t m.
Proof.
  intros L N [[T [A U]] I] NZ.
  pose proof (proj1 (preserved _ _ _ _ _ _ L N T A U NZ)) as R.
  destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [d H].
  pose proof (WbRobCapture.outcome _ _ _ _ _ _ (prefix _ _ _ _ _ L T) (WbRobEdge.physical _ N)) as Q.
  cbv zeta in Q. destruct (WbRobEnqueue.selected _ _ _ _ H N I) as [F C].
  unfold replaced in F. rewrite R,F,(WbRobExpected.mux _ _ _ H N),C in Q. exact Q.
Qed.
Theorem once start env snapshots k i t m :
  DutTrace.legal start env snapshots (S k) ->
  Priority.event (env k) (env (S k)) (fst (snapshots k)) i ->
  let retire := fst (snapshots k) in let n := RobPhysical.index retire i in
  CsrIrq.taken retire = false -> Prf.preg retire i <> 0 ->
  allocated_lane snapshots k n t m -> expects snapshots t m ->
  exists j, (S (S t)<=j<k)%nat /\ clears snapshots j n /\ causes (fst (snapshots j)) n /\
    forall u, (S (S t)<=u<k)%nat -> clears snapshots u n -> u=j.
Proof.
  intros L E retire n IRQ NZ A Exp.
  pose proof (DutEdge.previous _ _ _ _ L) as K.
  destruct (RobPhysical.event _ _ _ _ _ L E) as (I & C & _).
  destruct (Frame.at_edge _ _ _ _ K) as [d H].
  rewrite (slot_tag d retire _ H C I) in NZ. fold n in NZ.
  pose proof (proj1 (RobPort.coordinates _ _ C I)) as N. change (n<128)%nat in N.
  destruct (proj1 A) as [T [B U]].
  pose proof (proj2 (WbRobHistory.tags _ _ _ _ _ _ K T N U NZ)) as R.
  refine (WbRobTransition.once _ _ _ _ _ _ K N T U R _ _).
  - unfold waiting. rewrite (seeded _ _ _ _ _ _ _ K N A NZ). exact Exp.
  - exact (proj1 (proj2 (RobRetention.event _ _ _ _ _ L E i (Nat.le_refl _)) IRQ)).
Qed.
End WbRobExecution.
