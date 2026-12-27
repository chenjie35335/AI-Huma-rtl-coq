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
From Huma Require Import HumaDutWbRobMask HumaDutWbRobRest HumaDutWbRobStep HumaDutWbRobKeep HumaDutWbRobEdge.
From Huma Require Import HumaDutWbRobLanes.
From Huma Require Import HumaDutWbRobLoadRows HumaDutWbRobLoadFire HumaDutWbRobCapture HumaDutWbRobPending HumaDutWbRobSelect HumaDutWbRob HumaDutRobDoneIndex.
From Huma Require Import HumaDutWbRobFall HumaDutWbRobRetained.
Module WbRobTransition.
Import WbRobEdge WbRobRetained.
Definition waiting st n := Z.testbit (RobIndex.phy_pending st n) 0 = true.
Definition clears (snapshots:nat->IFF) j n :=
  waiting (fst (snapshots j)) n /\ ready (fst (snapshots (S j))) n.
Definition causes st n := WbRobFall.int_hit st n \/ WbRobLoadFire.claims st n.
Lemma find (snapshots:nat->IFF) p k n :
  (p<=k)%nat -> waiting (fst (snapshots p)) n -> ready (fst (snapshots k)) n ->
  exists j, (p<=j<k)%nat /\ clears snapshots j n.
Proof.
  induction k as [|k IH]; intros P W R.
  - replace p with O in W by lia. unfold waiting in W. unfold ready in R. congruence.
  - destruct (Nat.eq_dec p (S k)) as [->|D].
    + unfold waiting in W. unfold ready in R. congruence.
    + destruct (Z.testbit (RobIndex.phy_pending (fst (snapshots k)) n) 0) eqn:B.
      * exists k. split;[lia|exact (conj B R)].
      * destruct (IH ltac:(lia) W B) as [j [J C]]. exists j. split;[lia|exact C].
Qed.
Lemma order start env snapshots p k n j u :
  DutTrace.legal start env snapshots k -> (n<128)%nat ->
  unallocated snapshots p k n ->
  (p<=j<k)%nat -> clears snapshots j n -> (p<=u<k)%nat -> clears snapshots u n -> (u<=j)%nat.
Proof.
  intros L N U J [_ R] B [W _].
  destruct (Nat.le_gt_cases u j) as [A|A];[exact A|].
  pose proof (preserve _ _ _ (S j) k n L ltac:(lia) N
    (fun m M => U m ltac:(lia)) R u ltac:(lia)) as Q.
  unfold waiting in W. unfold ready in Q. congruence.
Qed.
Theorem once start env snapshots p k n :
  DutTrace.legal start env snapshots k -> (n<128)%nat -> (p<=k)%nat ->
  unallocated snapshots p k n ->
  (forall j, (p<=j<k)%nat -> flag (fst (snapshots j)) PhysicalGuard.running=true) ->
  waiting (fst (snapshots p)) n -> ready (fst (snapshots k)) n ->
  exists j, (p<=j<k)%nat /\ clears snapshots j n /\ causes (fst (snapshots j)) n /\
    forall u, (p<=u<k)%nat -> clears snapshots u n -> u=j.
Proof.
  intros L N P U R W Q.
  destruct (find _ _ _ _ P W Q) as [j [J C]]. exists j. split;[exact J|]. split;[exact C|].
  split.
  - exact (WbRobFall.step _ _ _ _ _ (prefix _ _ _ _ (S j) L ltac:(lia)) N
      (R j J) (U j J) (proj1 C) (proj2 C)).
  - intros u B A. apply Nat.le_antisymm.
    + exact (order _ _ _ _ _ _ _ _ L N U J C B A).
    + exact (order _ _ _ _ _ _ _ _ L N U B A J C).
Qed.
End WbRobTransition.
