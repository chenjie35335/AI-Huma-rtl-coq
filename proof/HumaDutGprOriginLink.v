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
From Huma Require Import HumaDutGprOriginId HumaDutGprOrigin HumaDutGprOriginMatch
 HumaDutWbRobOrigin HumaDutWbRobIngress HumaDutRobDoneAllocation HumaDutRobDoneRetention
 HumaDutRobDoneDispatch HumaDutRobDoneBank HumaDutRobDonePhysical HumaDutSqNextFields HumaDutSqNextEntries
 HumaDutRobDonePort HumaDutRobDoneCursor HumaDutRobDoneIndex HumaDutMatchRead HumaDutMatchReplay
 HumaDutRobFlags HumaDutRobMask HumaDutGprCommit HumaDutGprOriginCert HumaDutGprOriginEdge.
Module GprOriginLink.
Import WbRobRest WbRobRetained WbRobAlloc MatchTree MatchDispatch MatchMux.
Lemma layout_tag d st r : observed d st -> well (layout r) ->
  StqWrite.cut (contents st (layout r)) 27 7 = pick st 7 (f14 r).
Proof.
  intros H T. assert (A:proper 7 (f14 r)) by (cbn [well layout] in T;tauto).
  pose proof (proj1 (good_tap d st H 7 _ ltac:(lia) A)) as X.
  cbn [contents width_of_tree layout].
  repeat (rewrite StqWrite.cut_split by lia;
    cbv [Z.ltb Z.compare Pos.compare Pos.compare_cont Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double Z.pred_double Z.succ_double Z.double Pos.add Pos.add_carry Pos.succ]).
  rewrite StqWrite.cut_zero by lia. exact (Z.mod_small _ _ X).
Qed.
Lemma read d st b tail : observed d st -> verified (b::tail) ->
  map src_lane (b::tail) = rev dispatch ->
  StqWrite.cut (word st (id (res b))) 27 7 =
    match chosen st (b::tail) with Some r => pick st 7 (f14 r) | None => 0 end.
Proof.
  intros H V P.
  assert (L : Forall (fun r => well (layout r)) (map src_lane (b::tail))).
  { rewrite P. apply Forall_rev. exact MatchDispatch.checked. }
  pose proof (proj2 (decode d st H _ V (proj1 (Forall_map _ _ _) L))) as A.
  change (rd d st (id (res b)) = value 146 (eval st (b::tail))) in A.
  rewrite (proj1 (typed _ _ H _ _ _ _ (width_of _ _ _ (proj1 V)))) in A.
  unfold word at 1. rewrite A.
  change (StqWrite.cut (eval st (b::tail)) 27 7 = match chosen st (b::tail) with Some r => pick st 7 (f14 r) | None => 0 end).
  unfold eval. destruct (chosen st (b::tail)) as [r|] eqn:E; [|reflexivity].
  exact (layout_tag d st _ H (proj1 (Forall_forall _ _) L r (selected _ _ _ E))).
Qed.
Lemma lane st i : (i<8)%nat ->
  pick st 7 (f14 (WbRobIngress.lane i)) = RobDispatch.index st i.
Proof.
  intro I.
  assert (Y:pick st 7 (f14 (WbRobIngress.lane i)) =
    bitSlice (word st (nth i RobDispatch.destination 0)) 0 7).
  { do 8 (destruct i;[reflexivity|]);lia. }
  rewrite Y,bitSlice_alt by lia. unfold bitSlice'. rewrite Z.div_1_r. reflexivity.
Qed.
Lemma fresh_id d st n : observed d st -> (n<128)%nat -> WbRobEdge.replaced st n=true ->
  GprOriginId.incoming st n = Z.of_nat n.
Proof.
  intros H N A. destruct (WbRobOrigin.bank _ N) as [M I].
  destruct (proj1 (Forall_forall _ _) MatchRoutes.all _ I) as [V P].
  assert (B:(n mod 8 < 8)%nat) by (apply Nat.mod_upper_bound;lia).
  assert (L:(n/8 < 16)%nat) by (apply Nat.div_lt_upper_bound;lia).
  rewrite (RobRetention.replaced _ _ N) in A. unfold RobAllocation.fire in A.
  rewrite (RobBank.enabled d st H _ _ B L),andb_true_iff,Z.eqb_eq in A.
  change (StqWrite.cut (word st (id (fresh (WbRobEdge.entry n)))) 27 7 = Z.of_nat n).
  rewrite M. pose proof (WbRobIngress.chosen d st n H) as C.
  destruct (MatchPath.route n) as [|b tail];[discriminate P|].
  cbn [MatchPath.headbank]. rewrite (read d st _ _ H V P),C.
  destruct (RobBank.choice st (n mod 8) 8) as [i|] eqn:R;[|destruct A as [F _];discriminate].
  destruct A as [_ Q]. apply (proj1 (RobAllocation.choice_hit _ _ H (n mod 8) 8 i ltac:(lia))) in R.
  destruct R as [J T]. destruct (proj1 (RobAllocation.match_lane _ _ _ ) T) as [U D].
  cbn [option_map]. rewrite (lane _ _ J).
  change (RobDispatch.index st i/8 = Z.of_nat (n/8)) in Q.
  rewrite Nat2Z.inj_div in Q. rewrite Nat2Z.inj_mod in D.
  pose proof (Z.div_mod (RobDispatch.index st i) 8 ltac:(lia)).
  pose proof (Z.div_mod (Z.of_nat n) 8 ltac:(lia)). lia.
Qed.
Lemma retained start env snapshots j n :
  DutTrace.legal start env snapshots (S j) -> (n<128)%nat ->
  GprOrigin.replay snapshots (S j) n <> 0 ->
  GprOriginId.stored (fst (snapshots (S j))) n = Z.of_nat n.
Proof.
  induction j as [|j IH];intros L N X;[contradiction|].
  pose proof (DutEdge.previous _ _ _ _ L) as P.
  rewrite (GprOriginId.capture _ _ _ _ _ L N).
  cbn [GprOrigin.replay] in X.
  destruct (flag (fst (snapshots (S j))) PhysicalGuard.running);[|contradiction].
  destruct (WbRobEdge.replaced (fst (snapshots (S j))) n) eqn:A.
  - destruct (Frame.at_edge _ _ _ _ P) as [d H]. exact (fresh_id _ _ _ H N A).
  - exact (IH P N X).
Qed.
Lemma row_id start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
  let st:=fst (snapshots (S j)) in
  MatchRead.robid st i = GprOriginId.stored st (RobPhysical.index st i).
Proof.
  intros L I st. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (RobCursor.on_trace _ _ _ _ L) as V.
  change (StqWrite.cut (word st (Dest.row i)) 27 7 =
    GprOriginId.stored st (RobPhysical.index st i)).
  rewrite (RobPhysical.read d st i H V I).
  set (n:=RobPhysical.index st i).
  assert (N:(n<128)%nat) by exact (proj1 (RobPort.coordinates _ _ V I)).
  assert (A:(n mod 8 < 8)%nat) by (apply Nat.mod_upper_bound;lia).
  assert (B:(n/8 < 16)%nat) by (apply Nat.div_lt_upper_bound;lia).
  exact (SqNextFields.read d st H (n mod 8) (n/8) 27 (SqNextEntries.start (n mod 8) (n/8)+24) 7 A B eq_refl).
Qed.
Theorem same_packet start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
  GprOrigin.source snapshots (S j) i <> 0 ->
  MatchReplay.dispatched snapshots (S j) i =
    GprOriginMatch.insn (GprOrigin.source snapshots (S j) i).
Proof.
  intros L I NZ. apply (GprOriginMatch.dispatched _ _ _ _ _ L I).
  rewrite (row_id _ _ _ _ _ L I),
    (retained _ _ _ _ (RobPhysical.index (fst (snapshots (S j))) i) L (proj1 (RobPort.coordinates _ _ (RobCursor.on_trace _ _ _ _ L) I)) NZ).
  exact (Nat2Z.id _).
Qed.
Theorem writer start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
  GprCommit.destination (fst (snapshots (S j))) i <> 0 ->
  MatchReplay.dispatched snapshots (S j) i =
    GprOriginMatch.insn (GprOrigin.source snapshots (S j) i).
Proof.
  intros L I X. apply (same_packet _ _ _ _ _ L I).
  intro Z0. rewrite (GprOrigin.exact_destination _ _ _ _ _ L I),Z0 in X.
  apply X. reflexivity.
Qed.
End GprOriginLink.
