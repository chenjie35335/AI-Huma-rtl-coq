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
From Huma Require Import HumaDutWbRobExecution HumaDutWbRobFall HumaDutWbRobLoadFire.
From Huma Require Import HumaDutWbRobOrdinary.
Module WbRobFlow.
Import WbRob WbRobEdge WbRobRetained WbRobOrigin WbRobPacket WbRobExclusive WbRobOwner WbRobLatest WbRobEnqueue WbRobOwned WbRobNonzero WbRobTransition WbRobExecution.
(* Every reply matching this tag has to belong to this entry while G0
   is outstanding. Replies need not be unique within one cycle. *)
Definition ownership st n a :=
  forall l r, In (l,r) WbRobExclusive.routes -> ArbResults.hit st a l r=true ->
  waiting st n /\ exists w, In (w,(l,r)) mapping /\ rob_idx st w=Z.of_nat n.
Definition agrees st n y :=
  forall w l r, In (w,(l,r)) mapping -> enabled st w=true -> rob_idx st w=Z.of_nat n ->
    ArbInteger.result st r=y.
Lemma results d st n a y :
  observed d st -> ownership st n a -> agrees st n y ->
  forall x, In x (ArbResults.results st a) -> x=y.
Proof.
  intros H Bound Ag x X.
  destruct (from_lane _ _ _ _ _ X) as (l & r & I & T & ->).
  destruct (Bound _ _ I T) as [_ [w [M W]]].
  rewrite (WbRobPacket.route d st _ _ _ _ H M) in T.
  unfold sent in T. rewrite !andb_true_iff in T.
  exact (Ag _ _ _ M (proj2 (proj1 (proj1 T))) W).
Qed.
Lemma quiet st n a :
  ownership st n a -> ready st n -> ArbResults.results st a = [].
Proof.
  intros A B. destruct (ArbResults.results st a) as [|x xs] eqn:E;[reflexivity|].
  assert (X:In x (ArbResults.results st a)) by (rewrite E;now left).
  destruct (from_lane _ _ _ _ _ X) as (l & r & I & T & _).
  pose proof (proj1 (A _ _ I T)) as C. unfold ready in B. unfold waiting in C. congruence.
Qed.
Lemma later start env snapshots j k n a :
  DutTrace.legal start env snapshots k -> (n<128)%nat ->
  unallocated snapshots j k n -> clears snapshots j n ->
  (forall p, (j<=p<k)%nat -> ownership (fst (snapshots p)) n a) ->
  forall p, (j<p<k)%nat -> ArbResults.results (fst (snapshots p)) a = [].
Proof.
  intros L N U [_ R] A p P.
  apply (quiet _ n _ (A p ltac:(lia))).
  exact (preserve _ _ _ (S j) k n L ltac:(lia) N (fun m B => U m ltac:(lia)) R p ltac:(lia)).
Qed.
End WbRobFlow.
