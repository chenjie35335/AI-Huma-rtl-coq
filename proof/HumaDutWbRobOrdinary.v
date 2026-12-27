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
From Huma Require Import HumaDutWbRobExecution HumaDutWbRobExplain HumaDutWbRobClass
 HumaDutWbRobGroup HumaDutMatchLatch HumaDutCapture HumaDutStqWrite.
Module WbRobOrdinary.
Import WbRob WbRobEdge WbRobRetained WbRobOrigin WbRobPacket WbRobExclusive WbRobOwner WbRobLatest WbRobEnqueue WbRobOwned WbRobNonzero WbRobTransition WbRobExecution MatchDispatch.
Lemma latches : Forall (fun r =>
  Capture.ff 5 (f21 r) (MatchLatch.whole r 109) /\
  Capture.ff 1 (f6 r) (MatchLatch.whole r 132)) dispatch.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Definition packet (snapshots:nat->IFF) t m :=
  word (fst (snapshots t)) (MatchLatch.source (WbRobEnqueue.lane m)).
Definition ordinary snapshots t m :=
  WbRobGroup.standard (StqWrite.cut (packet snapshots t m) 109 5) /\
  StqWrite.cut (packet snapshots t m) 132 1 = 0.
Lemma mask start env snapshots k n t m :
  DutTrace.legal start env snapshots k -> allocated_lane snapshots k n t m ->
  ordinary snapshots t m -> expects snapshots t m.
Proof.
  intros L [[T _] [[M _] _]] P.
  pose proof (prefix _ _ _ _ (S t) L ltac:(lia)) as K.
  destruct (Frame.at_edge _ _ _ _ K) as [d H].
  assert (I:In (WbRobEnqueue.lane m) dispatch) by (apply nth_In;exact M).
  apply (WbRobClass.expect _ _ _ H I).
  destruct (proj1 (Forall_forall _ _) latches _ I) as [X Y].
  destruct (DutEdge.at_edge _ _ _ _ K) as [e [G U]].
  unfold WbRobGroup.normal. rewrite (Capture.capture _ _ _ G U _ _ _ X),
    (Capture.capture _ _ _ G U _ _ _ Y). exact P.
Qed.
Definition contract (snapshots:nat->IFF) k i y :=
  let retire:=fst (snapshots k) in let n:=RobPhysical.index retire i in
  if Prf.preg retire i =? 0 then 0=y
  else CsrIrq.taken retire=false /\ forall t m, allocated_lane snapshots k n t m ->
    ordinary snapshots t m /\ WbRobExplain.route snapshots t k m n y.
Theorem value start env snapshots k i y :
  DutTrace.legal start env snapshots (S k) ->
  Priority.event (env k) (env (S k)) (fst (snapshots k)) i ->
  contract snapshots k i y -> Bus.source (fst (snapshots (S k))) i rd_data = y.
Proof.
  intros L E P. apply (WbRobExplain.value _ _ _ _ _ _ L E).
  unfold WbRobExplain.contract,contract in *. cbv zeta in P |- *.
  destruct (Prf.preg _ _ =? 0);[exact P|].
  split;[exact (proj1 P)|]. intros t m A. destruct (proj2 P _ _ A) as [C R].
  exact (conj (mask _ _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) A C) R).
Qed.
End WbRobOrdinary.
