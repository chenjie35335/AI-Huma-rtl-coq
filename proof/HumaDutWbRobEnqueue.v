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
Module WbRobEnqueue.
Import WbRob WbRobEdge WbRobRetained WbRobOrigin WbRobPacket WbRobExclusive WbRobOwner WbRobLatest.
Definition lane := WbRobIngress.lane.
Definition targets st n i := RobEnqueue.active st i /\ RobDispatch.index st i = Z.of_nat n.
Lemma selected d st n i : observed d st -> (n<128)%nat -> targets st n i ->
  replaced st n = true /\ choice st n = Some (lane i).
Proof.
  intros H N A. split.
  - rewrite (RobRetention.replaced _ _ N). apply (proj2 (RobAllocation.exact_lane _ _ H _ N)).
    exists i. exact A.
  - unfold choice. rewrite (WbRobIngress.chosen _ _ n H).
    assert (X:RobBank.choice st (n mod 8) 8=Some i).
    { apply (proj2 (RobAllocation.choice_hit d st H (n mod 8) 8 i ltac:(lia))).
      destruct A as [[I B] D]. split;[exact I|].
      apply RobAllocation.match_lane. split;[exact B|]. now rewrite D,Nat2Z.inj_mod. }
    rewrite X. reflexivity.
Qed.
Lemma same d st n i j : observed d st -> targets st n i -> targets st n j -> i=j.
Proof.
  intros H [A X] [B Y]. destruct (Nat.lt_trichotomy i j) as [D|[D|D]];[|exact D|].
  - exfalso. apply (RobEnqueue.different_bank _ _ H _ _ A B D). congruence.
  - exfalso. apply (RobEnqueue.different_bank _ _ H _ _ B A D). congruence.
Qed.
Theorem allocation d st n r : observed d st -> (n<128)%nat ->
  (replaced st n=true /\ choice st n=Some r <->
   exists i, targets st n i /\ r=lane i).
Proof.
  intros H N. split.
  - intros [A B]. rewrite (RobRetention.replaced _ _ N) in A.
    destruct (proj1 (RobAllocation.exact_lane _ _ H _ N) A) as [i T].
    exists i. split;[exact T|]. pose proof (proj2 (selected _ _ _ _ H N T)). congruence.
  - intros [i [T ->]]. exact (selected _ _ _ _ H N T).
Qed.
End WbRobEnqueue.
