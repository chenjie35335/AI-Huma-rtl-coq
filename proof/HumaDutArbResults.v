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
Module ArbResults.
Import ArbExec ArbIssue.
Definition hit st a (l:lane) r :=
  (flag st PhysicalGuard.running && ArbKill.keep st (snd l)) &&
    (pick st 7 (regtag r) =? a).
Fixpoint outputs_of st a (ls:list lane) (rs:list ArbExec.route) :=
  match ls,rs with
  | l::tl,r::tr => let next := outputs_of st a tl tr in
    if hit st a l r then ArbInteger.result st r :: next else next
  | _,_ => [] end.
Lemma bus d st a ls rs :
  observed d st -> Forall2 ArbExec.linked ls rs ->
  replies st a ls = outputs_of st a ls rs.
Proof.
  intros H V. induction V as [|l r ls rs K T IH];[reflexivity|].
  pose proof (ArbExec.path d st _ _ H K) as P. rewrite (ArbInteger.selected d st H) in P.
  destruct K as [X [Y _]].
  assert (B : match_tag st a l = hit st a l r).
  { unfold match_tag,hit,ArbVectors.tag,ArbVectors.fetch. rewrite X.
    destruct (flag st PhysicalGuard.running);reflexivity. }
  unfold replies in *. cbn [outputs_of filter]. rewrite B.
  destruct (hit st a l r) eqn:E;[|exact IH].
  cbn [map]. rewrite IH. f_equal.
  unfold hit in E. apply andb_true_iff in E as [E _]. apply andb_true_iff in E as [R _].
  unfold data,ArbVectors.data,ArbVectors.fetch. rewrite Y,R. exact P.
Qed.
Definition results st a := outputs_of st a lanes routes.
Local Opaque lanes routes.
Lemma agree d st a y : observed d st ->
  (ArbProducer.agreeing st a y <->
    results st a <> [] /\ forall z, In z (results st a) -> z = y).
Proof.
  intro H. unfold results. rewrite <- (bus d st _ _ _ H routes_checked).
  split.
  - intros [[l [L M]] A]. split.
    + assert (I:In (data st l) (replies st a lanes)).
      { unfold replies. apply in_map. apply filter_In. auto. }
      intro E. rewrite E in I. contradiction.
    + intros z Z0. apply in_map_iff in Z0 as [q [<- I]]. apply A. now apply filter_In.
  - intros [K V]. split.
    + unfold replies in K.
      destruct (filter (match_tag st a) lanes) as [|l ls] eqn:E;[contradiction|].
      exists l. unfold ArbProducer.eligible. apply (proj1 (filter_In (match_tag st a) l lanes)). rewrite E. now left.
    + intros l [I T]. apply V. unfold replies. apply in_map. apply filter_In. auto.
Qed.
Lemma quiet d st a : observed d st ->
  (ArbProducer.quiet st a <-> results st a = []).
Proof.
  intro H. unfold results. rewrite <- (bus d st _ _ _ H routes_checked), <- ArbProducer.silent.
  unfold issue. destruct (replies st a lanes);[split;reflexivity|split;discriminate].
Qed.

End ArbResults.
