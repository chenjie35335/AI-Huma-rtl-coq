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
From Huma Require Import HumaDutWbRobMask HumaDutWbRobStep HumaDutWbRobRest HumaDutWbRobKeep
 HumaDutWbRob HumaDutWbRobPending HumaDutRobDoneIndex HumaDutWbRobCapture
 HumaDutWbRobTail0 HumaDutWbRobTail1 HumaDutWbRobTail2 HumaDutWbRobTail3
 HumaDutWbRobTail4 HumaDutWbRobTail5 HumaDutWbRobTail6 HumaDutWbRobTail7.
Module WbRobEdge.
Import WbRob WbRobRest WbRobCapture.
Local Notation net := (row_at cells).
Definition tails := (tail0 ++ tail1 ++ tail2 ++ tail3 ++ tail4 ++ tail5 ++ tail6 ++ tail7)%list.
Lemma append n xs ys :
  table net n xs -> table net (n+List.length xs) ys -> table net n (xs ++ ys)%list.
Proof.
  revert n. induction xs as [|x xs IH];intros n A B.
  - rewrite Nat.add_0_r in B. exact B.
  - cbn [List.length] in B. rewrite Nat.add_succ_r in B. destruct A as [C D].
    exact (conj C (IH (S n) D B)).
Qed.
Lemma all_rows : table net O tails.
Proof.
  unfold tails.
  apply append;[exact tail0_checked|]. apply append;[exact tail1_checked|].
  apply append;[exact tail2_checked|]. apply append;[exact tail3_checked|].
  apply append;[exact tail4_checked|]. apply append;[exact tail5_checked|].
  apply append;[exact tail6_checked|exact tail7_checked].
Qed.
Lemma at_n n xs i r :
  table net n xs -> nth_error xs i = Some r -> verified net (n+i) r.
Proof.
  revert n i. induction xs as [|x xs IH];intros n [|i] A R;try discriminate.
  - injection R as ->. rewrite Nat.add_0_r. exact (proj1 A).
  - rewrite Nat.add_succ_r. exact (IH (S n) i (proj2 A) R).
Qed.
Definition dummy := let x := L 0 0 0 in Tail x [] x (ArbBus.Zero 1) x x x x x.
Definition entry n := nth n tails dummy.
Lemma physical n : (n<128)%nat -> verified net n (entry n).
Proof. intro N. exact (at_n O tails n _ all_rows (nth_error_nth' tails dummy N)). Qed.

Definition ready st n := Z.testbit (RobIndex.phy_pending st n) 0 = false.
Definition replaced st n := reuse st (entry n).
Lemma capture start env snapshots j n :
  DutTrace.legal start env snapshots (S j) -> (n<128)%nat ->
  let st := fst (snapshots j) in let after := fst (snapshots (S j)) in
  replaced st n = false ->
  Z.testbit (WbRobPending.residual st n) 0 = false -> ready after n.
Proof.
  intros L N st after R Q. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
  unfold ready. unfold replaced in R.
  pose proof (outcome _ _ _ _ _ _ L (physical _ N)) as E.
  change (RobIndex.phy_pending after n = if flag st PhysicalGuard.running then
    if reuse st (entry n) then allocated st (entry n) else remaining st (entry n) else 0) in E.
  rewrite E,R. destruct (flag st PhysicalGuard.running);[|reflexivity].
  exact (preserved d st n _ H (physical _ N) Q).
Qed.
Lemma stable start env snapshots j n :
  DutTrace.legal start env snapshots (S j) -> (n<128)%nat ->
  replaced (fst (snapshots j)) n = false ->
  ready (fst (snapshots j)) n -> ready (fst (snapshots (S j))) n.
Proof.
  intros L N R Q. apply (capture _ _ _ _ n L N R).
  destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
  rewrite (WbRobPending.exact_mask d _ H _ N).
  destruct (WbRobPending.any_hit _ _);[rewrite Z.land_spec,andb_false_r|exact Q];reflexivity.
Qed.
Theorem on_trace start env snapshots j w l r a :
  DutTrace.legal start env snapshots (S j) ->
  In (w,(l,r)) mapping ->
  let st := fst (snapshots j) in let after := fst (snapshots (S j)) in
  let n := Z.to_nat (rob_idx st w) in
  Arb.hit after a (fst l) = true ->
  regtag st w = a /\
  word after (id (Arb.payload (fst l))) = ArbInteger.result st r /\
  (n<128)%nat /\ (replaced st n = false -> ready after n).
Proof.
  intros L M st after n Hit.
  destruct (WbRobPending.on_trace _ _ _ _ _ _ _ _ L M Hit) as (A & B & N & X).
  refine (conj A (conj B (conj N _))). intro R.
  apply (capture _ _ _ _ n L N R). fold st n in X.
  fold st. rewrite X,Z.land_spec. destruct (Z.testbit _ 0);reflexivity.
Qed.
End WbRobEdge.
