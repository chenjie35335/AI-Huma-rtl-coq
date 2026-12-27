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
Module WbRobResident.
Import WbRob WbRobEdge WbRobRetained WbRobOrigin WbRobPacket WbRobExclusive WbRobOwner WbRobLatest WbRobEnqueue.
Definition live st n := exists x, 0<=x<Done.count st /\ RobProgress.address st x = Z.of_nat n.
Definition resident (snapshots:nat->IFF) t k n :=
  forall p, (S (S t)<=p<k)%nat -> live (fst (snapshots p)) n.
Lemma retained start env snapshots t k n :
  DutTrace.legal start env snapshots k -> (n<128)%nat ->
  resident snapshots t k n -> unallocated snapshots (S (S t)) k n.
Proof.
  intros L N A [|p] P;[lia|]. destruct (A (S p) P) as [x [X E]].
  pose proof (prefix _ _ _ _ (S p) L ltac:(lia)) as K.
  destruct (RobCapacity.on_trace _ _ _ _ K) as [V B].
  destruct (Frame.at_edge _ _ _ _ K) as [d H].
  rewrite (RobRetention.replaced _ _ N). exact (RobAllocation.occupied _ _ H _ _ V B N X E).
Qed.
Lemma reset_free start env snapshots k n :
  DutTrace.legal start env snapshots (S k) -> live (fst (snapshots (S k))) n ->
  flag (fst (snapshots k)) PhysicalGuard.running = true.
Proof.
  intros L [x [X A]]. pose proof (DutEdge.previous _ _ _ _ L) as P.
  destruct (RobCapacity.reset_value _ _ _ _ P) as [[|] R].
  - exact (WbRobCommit.running _ _ _ _ P R).
  - rewrite (RobOccupancy.on_trace _ _ _ _ false L R) in X. lia.
Qed.
Lemma committed start env snapshots k i :
  DutTrace.legal start env snapshots (S k) ->
  Priority.event (env k) (env (S k)) (fst (snapshots k)) i ->
  live (fst (snapshots k)) (RobPhysical.index (fst (snapshots k)) i).
Proof.
  intros L V. destruct (proj1 (RobProgress.event _ _ _ _ _ L V)) as [P [A [B [I _]]]].
  exists (Z.of_nat i). split;[unfold RobCapacity.bounded in B;lia|].
  symmetry. apply RobProgress.index.
Qed.
End WbRobResident.
