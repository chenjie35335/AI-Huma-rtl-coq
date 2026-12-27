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
Module WbRobGeneration.
Import WbRob WbRobEdge WbRobRetained WbRobOrigin WbRobPacket WbRobExclusive WbRobOwner WbRobLatest WbRobEnqueue WbRobResident WbRobOwned.
Definition origin env snapshots k n t m :=
  RobHistory.continuous env snapshots (S t) k n /\ issued snapshots t n m.
Lemma source start env snapshots k n :
  DutTrace.legal start env snapshots k -> RobHistory.sourced env snapshots k n ->
  exists t m, origin env snapshots k n t m.
Proof.
  intros L [[|t] [[A [C U]] [B [m M]]]].
  - pose proof (proj1 (C O ltac:(lia))) as R.
    destruct L as (x & ins & outs & rows & _ & _ & _ & _ & _ & Z & _).
    discriminate (Retire.unique _ _ _ _ _ R Z).
  - exists t,m. exact (conj (conj A (conj C U)) M).
Qed.
Lemma held env snapshots k n t m :
  origin env snapshots k n t m ->
  (S (S t)<=k)%nat /\ (n<128)%nat /\ resident snapshots t k n /\ live (fst (snapshots k)) n.
Proof.
  intros [[A [C U]] I].
  assert (Q:forall p, (S (S t)<=p<=k)%nat -> RobRecover.resident (fst (snapshots p)) n).
  { intros [|p] P;[lia|]. exact (proj2 (proj2 (C p ltac:(lia)))). }
  destruct (Q k ltac:(lia)) as [N B]. split;[lia|]. split;[exact N|].
  split;[intros p P;exact (proj2 (Q p ltac:(lia)))|exact B].
Qed.
Lemma packet start env snapshots k n t m :
  DutTrace.legal start env snapshots k -> origin env snapshots k n t m ->
  WbRobSource.selected snapshots k n t (WbRobEnqueue.lane m) /\
  (forall p, (S (S t)<=p<=k)%nat -> recorded_tag (fst (snapshots p)) n = rename snapshots t m).
Proof.
  intros L O. destruct (held _ _ _ _ _ _ O) as (T & N & R & V).
  destruct O as [[_ [_ U]] A].
  destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [d H].
  destruct (WbRobEnqueue.selected _ _ _ _ H N A) as [B C].
  split;[exact (conj (conj T (conj B U)) C)|exact (path _ _ _ _ _ _ _ L T N A R V)].
Qed.
Lemma unique start env snapshots k n t m u l :
  DutTrace.legal start env snapshots k ->
  origin env snapshots k n t m -> origin env snapshots k n u l -> t=u /\ m=l.
Proof.
  intros L A B. destruct (WbRobSource.unique _ _ _ _ _ _ _ (proj1 (packet _ _ _ _ _ _ _ L A))
    (proj1 (packet _ _ _ _ _ _ _ L B))) as [-> _].
  destruct (held _ _ _ _ _ _ A) as [T _].
  destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S u) L ltac:(lia))) as [d H].
  split;[reflexivity|exact (WbRobEnqueue.same _ _ _ _ _ H (proj2 A) (proj2 B))].
Qed.
End WbRobGeneration.
