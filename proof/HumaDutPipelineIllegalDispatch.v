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

Module PipelineIllegalDispatch.
Import WbRobRest WbRobRetained WbRobAlloc MatchTree MatchDispatch MatchMux.
Lemma layout_tag d st r  : observed d st -> well (layout r) ->
  StqWrite.cut (contents st (layout r)) 12 1 = pick st 1 (f20 r).
Proof.
  intros H T. assert (A:proper 1 (f20 r)) by (cbn [well layout] in *;tauto).
  pose proof (proj1 (good_tap d st H 1 _ ltac:(lia) A)) as X.
  cbn [contents width_of_tree layout] in *;
  repeat (rewrite StqWrite.cut_split by lia;
    cbv [Z.ltb Z.compare Pos.compare Pos.compare_cont Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double Z.pred_double Z.succ_double Z.double Pos.add Pos.add_carry Pos.succ]);
  rewrite StqWrite.cut_zero by lia; exact (Z.mod_small _ _ X).
Qed.
Lemma read d st b tail  : observed d st -> verified (b::tail) ->
  map src_lane (b::tail) = rev dispatch ->
  StqWrite.cut (word st (id (res b))) 12 1 =
    match chosen st (b::tail) with Some r => pick st 1 (f20 r) | None => 0 end.
Proof.
  intros H V P.
  assert (L : Forall (fun r => well (layout r)) (map src_lane (b::tail))).
  { rewrite P. apply Forall_rev. exact MatchDispatch.checked. }
  pose proof (proj2 (decode d st H _ V (proj1 (Forall_map _ _ _) L))) as A.
  change (rd d st (id (res b)) = value 146 (eval st (b::tail))) in A.
  rewrite (proj1 (typed _ _ H _ _ _ _ (width_of _ _ _ (proj1 V)))) in A.
  unfold word at 1. rewrite A.
  change (StqWrite.cut (eval st (b::tail)) 12 1 = match chosen st (b::tail) with Some r => pick st 1 (f20 r) | None => 0 end).
  unfold eval. destruct (chosen st (b::tail)) as [r|] eqn:E; [|reflexivity].
  exact (layout_tag d st _  H (proj1 (Forall_forall _ _) L r (selected _ _ _ E))).
Qed.
Lemma latch  : Forall (fun r => Capture.ff 1 (f20 r) (MatchLatch.whole r 7)) dispatch.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Definition packet st r  := StqWrite.cut (word st (MatchLatch.source r )) 7 1.
Definition selected_value before now n  :=
  match WbRobOrigin.choice now n with Some r => packet before r  | None => 0 end.
Definition incoming st n := StqWrite.cut (word st (id (fresh (WbRobEdge.entry n)))) 12 1.
Lemma incoming_field start env snapshots j n  :
  DutTrace.legal start env snapshots (S j) -> (n<128)%nat ->
  let now := fst (snapshots (S j)) in let before := fst (snapshots j) in
  incoming now n  = selected_value before now n .
Proof.
  intros L N now before. destruct (WbRobOrigin.bank _ N) as [A I].
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (proj1 (Forall_forall _ _) MatchRoutes.all _ I) as [V P].
  unfold incoming,selected_value,WbRobOrigin.choice. rewrite A.
  destruct (MatchPath.route n) as [|b tail];[discriminate P|].
  cbn [MatchPath.headbank]. rewrite (read d now _ _  H V P).
  destruct (chosen now (b::tail)) as [r|] eqn:E; [|reflexivity].
  pose proof (MatchMux.selected now _ _ E) as T. rewrite P in T.
  apply in_rev in T.
  destruct (DutEdge.at_edge _ _ _ _ L) as [e [G U]].
  exact (Capture.capture _ _ _ G U _ _ _ (proj1 (Forall_forall _ _) latch r T)).
Qed.
End PipelineIllegalDispatch.
