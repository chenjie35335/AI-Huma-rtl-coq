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
From Huma Require Import HumaDutWbRobCapture HumaDutWbRobOrigin HumaDutWbRobRest HumaDutWbRobEdge HumaDutWbRobRetained HumaDutWbRobAlloc
 HumaDutMatchTree HumaDutMatchDispatch HumaDutMatchMux HumaDutMatchRoutes HumaDutMatchLatch
 HumaDutMatchPath HumaDutStqWrite HumaDutCapture.
Module WbRobExpected.
Import WbRobRest WbRobRetained WbRobAlloc MatchTree MatchDispatch MatchMux.
Lemma layout_tag d st r : observed d st -> well (layout r) ->
  StqWrite.cut (contents st (layout r)) 16 3 = pick st 3 (f18 r).
Proof.
  intros H T. assert (A:proper 3 (f18 r)) by (cbn [well layout] in T;tauto).
  pose proof (proj1 (good_tap d st H 3 _ ltac:(lia) A)) as X.
  cbn [contents width_of_tree layout].
  repeat (rewrite StqWrite.cut_split by lia;
    cbv [Z.ltb Z.compare Pos.compare Pos.compare_cont Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double Z.pred_double Z.succ_double Z.double Pos.add Pos.add_carry Pos.succ]).
  rewrite StqWrite.cut_zero by lia. exact (Z.mod_small _ _ X).
Qed.
Lemma read d st b tail : observed d st -> verified (b::tail) ->
  map src_lane (b::tail) = rev dispatch ->
  StqWrite.cut (word st (id (res b))) 16 3 =
    match chosen st (b::tail) with Some r => pick st 3 (f18 r) | None => 0 end.
Proof.
  intros H V P.
  assert (L : Forall (fun r => well (layout r)) (map src_lane (b::tail))).
  { rewrite P. apply Forall_rev. exact MatchDispatch.checked. }
  pose proof (proj2 (decode d st H _ V (proj1 (Forall_map _ _ _) L))) as A.
  change (rd d st (id (res b)) = value 146 (eval st (b::tail))) in A.
  rewrite (proj1 (typed _ _ H _ _ _ _ (width_of _ _ _ (proj1 V)))) in A.
  unfold word at 1. rewrite A.
  change (StqWrite.cut (eval st (b::tail)) 16 3 = match chosen st (b::tail) with Some r => pick st 3 (f18 r) | None => 0 end).
  unfold eval. destruct (chosen st (b::tail)) as [r|] eqn:E; [|reflexivity].
  exact (layout_tag d st _ H (proj1 (Forall_forall _ _) L r (selected _ _ _ E))).
Qed.
Definition mask st r := pick st 3 (f18 r).
Lemma mux d st n : observed d st -> (n<128)%nat ->
  WbRobCapture.allocated st (WbRobEdge.entry n) =
   match WbRobOrigin.choice st n with Some r => mask st r | None => 0 end.
Proof.
  intros H N. destruct (WbRobOrigin.bank _ N) as [A I].
  destruct (proj1 (Forall_forall _ _) MatchRoutes.all _ I) as [V P].
  unfold WbRobCapture.allocated, WbRobOrigin.choice. rewrite A.
  destruct (MatchPath.route n) as [|b tail];[discriminate P|].
  exact (read d st _ _ H V P).
Qed.
End WbRobExpected.
