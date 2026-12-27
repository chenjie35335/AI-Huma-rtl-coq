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
From Huma Require Import HumaDutWbRobRest HumaDutWbRobEdge HumaDutWbRobRetained HumaDutWbRobAlloc
 HumaDutMatchTree HumaDutMatchDispatch HumaDutMatchMux HumaDutMatchRoutes HumaDutMatchLatch
 HumaDutMatchPath HumaDutStqWrite HumaDutCapture.
From Huma Require Import HumaDutStqFastTypeQOpEdge HumaDutGprOrigin HumaDutGprOriginMatch
 HumaDutWbRobOrigin HumaDutWbRobIngress HumaDutRobDoneAllocation HumaDutRobDoneRetention
 HumaDutRobDoneDispatch HumaDutRobDoneBank HumaDutRobDonePhysical HumaDutSqNextFields HumaDutSqNextEntries
 HumaDutRobDonePort HumaDutRobDoneCursor HumaDutRobDoneIndex HumaDutMatchRead HumaDutMatchReplay
 HumaDutRobFlags HumaDutRobMask HumaDutGprCommit HumaDutGprOriginCert HumaDutGprOriginEdge.
From Huma Require Import HumaDutRobDoneEnqueue.
Module StqFastTypeQOpLink.
Import WbRobRest WbRobRetained WbRobAlloc MatchTree MatchDispatch MatchMux.
Lemma layout_tag d st r : observed d st -> well (layout r) ->
  StqWrite.cut (contents st (layout r)) 66 7 = pick st 7 (f12 r).
Proof.
  intros H T. assert (A:proper 7 (f12 r)) by (cbn [well layout] in T;tauto).
  pose proof (proj1 (good_tap d st H 7 _ ltac:(lia) A)) as X.
  cbn [contents width_of_tree layout].
  repeat (rewrite StqWrite.cut_split by lia;
    cbv [Z.ltb Z.compare Pos.compare Pos.compare_cont Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double Z.pred_double Z.succ_double Z.double Pos.add Pos.add_carry Pos.succ]).
  rewrite StqWrite.cut_zero by lia. exact (Z.mod_small _ _ X).
Qed.
Lemma read d st b tail : observed d st -> verified (b::tail) ->
  map src_lane (b::tail) = rev dispatch ->
  StqWrite.cut (word st (id (res b))) 66 7 =
    match chosen st (b::tail) with Some r => pick st 7 (f12 r) | None => 0 end.
Proof.
  intros H V P.
  assert (L : Forall (fun r => well (layout r)) (map src_lane (b::tail))).
  { rewrite P. apply Forall_rev. exact MatchDispatch.checked. }
  pose proof (proj2 (decode d st H _ V (proj1 (Forall_map _ _ _) L))) as A.
  change (rd d st (id (res b)) = value 146 (eval st (b::tail))) in A.
  rewrite (proj1 (typed _ _ H _ _ _ _ (width_of _ _ _ (proj1 V)))) in A.
  unfold word at 1. rewrite A.
  change (StqWrite.cut (eval st (b::tail)) 66 7 = match chosen st (b::tail) with Some r => pick st 7 (f12 r) | None => 0 end).
  unfold eval. destruct (chosen st (b::tail)) as [r|] eqn:E; [|reflexivity].
  exact (layout_tag d st _ H (proj1 (Forall_forall _ _) L r (selected _ _ _ E))).
Qed.
Definition lane st i := pick st 7 (f12 (WbRobIngress.lane i)).
Definition choice st n := RobBank.choice st (n mod 8) 8.
Lemma fresh_id d st n : observed d st -> (n<128)%nat -> WbRobEdge.replaced st n=true ->
  exists i, choice st n = Some i /\ RobEnqueue.active st i /\ StqFastTypeQOpEdge.incoming st n = lane st i.
Proof.
  intros H N A. destruct (WbRobOrigin.bank _ N) as [M I].
  destruct (proj1 (Forall_forall _ _) MatchRoutes.all _ I) as [V P].
  assert (B:(n mod 8 < 8)%nat) by (apply Nat.mod_upper_bound;lia).
  assert (L:(n/8 < 16)%nat) by (apply Nat.div_lt_upper_bound;lia).
  rewrite (RobRetention.replaced _ _ N) in A. unfold RobAllocation.fire in A.
  rewrite (RobBank.enabled d st H _ _ B L),andb_true_iff,Z.eqb_eq in A.
  unfold choice. change (exists i, RobBank.choice st (n mod 8) 8 = Some i /\ RobEnqueue.active st i /\ StqWrite.cut (word st (id (fresh (WbRobEdge.entry n)))) 66 7 = lane st i).
  rewrite M. pose proof (WbRobIngress.chosen d st n H) as C.
  destruct (MatchPath.route n) as [|b tail];[discriminate P|].
  cbn [MatchPath.headbank]. rewrite (read d st _ _ H V P),C.
  destruct (RobBank.choice st (n mod 8) 8) as [i|] eqn:R;[|destruct A as [F _];discriminate].
  cbn [option_map]. exists i. split;[reflexivity|]. split;[|reflexivity].
  apply (proj1 (RobAllocation.choice_hit _ _ H (n mod 8) 8 i ltac:(lia))) in R.
  destruct R as [J T]. exact (conj J (proj1 (proj1 (RobAllocation.match_lane _ _ _) T))).
Qed.
End StqFastTypeQOpLink.
