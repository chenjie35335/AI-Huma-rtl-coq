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
From Huma Require Import HumaDutNpcDeepIqTagCert HumaDutNpcDeepIqTagEdge HumaDutWbRobOrigin.
Module NpcDeepIqTagDispatch.
Import WbRobRest WbRobRetained WbRobAlloc MatchTree MatchDispatch MatchMux NpcDeepIqTagCert.
Definition tap a := match a with Group => f9 | Slot => f10 end.
Lemma layout_tag d st r a : observed d st -> well (layout r) ->
  StqWrite.cut (contents st (layout r)) (off a) (width a) = pick st (width a) (tap a r).
Proof.
  intros H T. assert (A:proper (width a) (tap a r)) by (destruct a;cbn [well layout width tap] in *;tauto).
  pose proof (proj1 (good_tap d st H (width a) _ ltac:(destruct a;cbn [width];lia) A)) as X.
  destruct a;cbn [contents width_of_tree layout off width tap] in *;
  repeat (rewrite StqWrite.cut_split by lia;
    cbv [Z.ltb Z.compare Pos.compare Pos.compare_cont Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double Z.pred_double Z.succ_double Z.double Pos.add Pos.add_carry Pos.succ]);
  rewrite StqWrite.cut_zero by lia; exact (Z.mod_small _ _ X).
Qed.
Lemma read d st b tail a : observed d st -> verified (b::tail) ->
  map src_lane (b::tail) = rev dispatch ->
  StqWrite.cut (word st (id (res b))) (off a) (width a) =
    match chosen st (b::tail) with Some r => pick st (width a) (tap a r) | None => 0 end.
Proof.
  intros H V P.
  assert (L : Forall (fun r => well (layout r)) (map src_lane (b::tail))).
  { rewrite P. apply Forall_rev. exact MatchDispatch.checked. }
  pose proof (proj2 (decode d st H _ V (proj1 (Forall_map _ _ _) L))) as A.
  change (rd d st (id (res b)) = value 146 (eval st (b::tail))) in A.
  rewrite (proj1 (typed _ _ H _ _ _ _ (width_of _ _ _ (proj1 V)))) in A.
  unfold word at 1. rewrite A.
  change (StqWrite.cut (eval st (b::tail)) (off a) (width a) = match chosen st (b::tail) with Some r => pick st (width a) (tap a r) | None => 0 end).
  unfold eval. destruct (chosen st (b::tail)) as [r|] eqn:E; [|destruct a;reflexivity].
  exact (layout_tag d st _ a H (proj1 (Forall_forall _ _) L r (selected _ _ _ E))).
Qed.
Lemma latch a : Forall (fun r => Capture.ff (width a) (tap a r) (MatchLatch.whole r (src a))) dispatch.
Proof. destruct a;do 8 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Definition packet st r a := StqWrite.cut (word st (MatchLatch.source r)) (src a) (width a).
Definition selected_value before now n a :=
  match WbRobOrigin.choice now n with Some r => packet before r a | None => 0 end.
Lemma incoming_field start env snapshots j n a :
  DutTrace.legal start env snapshots (S j) -> (n<128)%nat ->
  let now := fst (snapshots (S j)) in let before := fst (snapshots j) in
  NpcDeepIqTagEdge.incoming now n a = selected_value before now n a.
Proof.
  intros L N now before. destruct (WbRobOrigin.bank _ N) as [A I].
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (proj1 (Forall_forall _ _) MatchRoutes.all _ I) as [V P].
  unfold NpcDeepIqTagEdge.incoming,selected_value,WbRobOrigin.choice. rewrite A.
  destruct (MatchPath.route n) as [|b tail];[discriminate P|].
  cbn [MatchPath.headbank]. rewrite (read d now _ _ a H V P).
  destruct (chosen now (b::tail)) as [r|] eqn:E; [|reflexivity].
  pose proof (MatchMux.selected now _ _ E) as T. rewrite P in T.
  apply in_rev in T.
  destruct (DutEdge.at_edge _ _ _ _ L) as [e [G U]].
  destruct a;exact (Capture.capture _ _ _ G U _ _ _ (proj1 (Forall_forall _ _) (latch _) r T)).
Qed.
End NpcDeepIqTagDispatch.
