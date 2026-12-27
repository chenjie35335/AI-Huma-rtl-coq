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
From Huma Require Import HumaDutGprOriginCert HumaDutGprOriginEdge HumaDutWbRobOrigin.
From Huma Require Import HumaDutPipelineRobGenerationEdge.
Module PipelineRobGenerationMux.
Import WbRobRest WbRobRetained WbRobAlloc MatchTree MatchDispatch MatchMux.
Lemma layout_tag d st r  : observed d st -> well (layout r) ->
  StqWrite.cut (contents st (layout r)) 26 1 = pick st 1 (f15 r).
Proof.
  intros H T. assert (A:proper 1 (f15 r)) by (cbn [well layout] in *;tauto).
  pose proof (proj1 (good_tap d st H 1 _ ltac:(lia) A)) as X.
  cbn [contents width_of_tree layout] in *;
  repeat (rewrite StqWrite.cut_split by lia;
    cbv [Z.ltb Z.compare Pos.compare Pos.compare_cont Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double Z.pred_double Z.succ_double Z.double Pos.add Pos.add_carry Pos.succ]);
  rewrite StqWrite.cut_zero by lia; exact (Z.mod_small _ _ X).
Qed.
Lemma read d st b tail  : observed d st -> verified (b::tail) ->
  map src_lane (b::tail) = rev dispatch ->
  StqWrite.cut (word st (id (res b))) 26 1 =
    match chosen st (b::tail) with Some r => pick st 1 (f15 r) | None => 0 end.
Proof.
  intros H V P.
  assert (L : Forall (fun r => well (layout r)) (map src_lane (b::tail))).
  { rewrite P. apply Forall_rev. exact MatchDispatch.checked. }
  pose proof (proj2 (decode d st H _ V (proj1 (Forall_map _ _ _) L))) as A.
  change (rd d st (id (res b)) = value 146 (eval st (b::tail))) in A.
  rewrite (proj1 (typed _ _ H _ _ _ _ (width_of _ _ _ (proj1 V)))) in A.
  unfold word at 1. rewrite A.
  change (StqWrite.cut (eval st (b::tail)) 26 1 = match chosen st (b::tail) with Some r => pick st 1 (f15 r) | None => 0 end).
  unfold eval. destruct (chosen st (b::tail)) as [r|] eqn:E; [|reflexivity].
  exact (layout_tag d st _  H (proj1 (Forall_forall _ _) L r (selected _ _ _ E))).
Qed.
From Huma Require Import HumaDutWbRobEnqueue HumaDutLdOwnerOrigin.
Lemma incoming d st n m : observed d st -> (n<128)%nat -> WbRobEnqueue.targets st n m ->
 PipelineRobGenerationEdge.incoming st n=snd (LdOwnerOrigin.assigned st m).
Proof.
 intros H N T. destruct (WbRobOrigin.bank _ N) as [A I].
 destruct (proj1 (Forall_forall _ _) MatchRoutes.all _ I) as [V P].
 pose proof (proj2 (WbRobEnqueue.selected _ _ _ _ H N T)) as C.
 unfold WbRobOrigin.choice in C. unfold PipelineRobGenerationEdge.incoming. rewrite A.
 destruct (MatchPath.route n) as [|b tail];[discriminate P|].
 change (StqWrite.cut (word st (id (res b))) 26 1=snd (LdOwnerOrigin.assigned st m)). rewrite (read d st _ _ H V P),C.
 pose proof (MatchMux.selected _ _ _ C) as J. rewrite P in J. apply in_rev in J.
 pose proof (proj1 (Forall_forall _ _) MatchDispatch.checked _ J) as B.
 assert (Q:proper 1 (f15 (WbRobEnqueue.lane m))) by (cbn [well layout] in B;tauto).
 pose proof (proj1 (good_tap d st H 1 _ ltac:(lia) Q)) as X.
 symmetry. exact (Z.mod_small _ _ X).
Qed.
End PipelineRobGenerationMux.
