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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutStateNextBundlePins HumaDutStateNextBundle HumaDutPc
 HumaDutStateNextRefine HumaDutStateNextOverwrite HumaDutStateNextCollision
 HumaDutArb HumaDutArbWriter HumaDutArbHistory HumaDutArbResults HumaDutArbReplay HumaDutPrfWriter.
From Huma Require Import HumaDutStateNextTimeline.
From Huma Require Import HumaDutArbIssue HumaDutArbInteger HumaDutArbKill HumaDutArbExec HumaDutArbProducer.
Module StateNextVisible.
Import StateNextTimeline.
Local Opaque ArbIssue.lanes ArbExec.routes.
Lemma active st a ls rs :
  ArbResults.outputs_of st a ls rs <> [] -> flag st PhysicalGuard.running = true.
Proof.
  induction ls as [|l ls IH] in rs |- *;destruct rs as [|r rs];try contradiction.
  cbn [ArbResults.outputs_of]. unfold ArbResults.hit at 1.
  destruct (flag st PhysicalGuard.running) eqn:F;[reflexivity|].
  intro N. specialize (IH rs N). discriminate.
Qed.
Lemma live start env snapshots k :
  DutTrace.legal start env snapshots k ->
  stale env snapshots k -> DutTrace.signal (env k) reset_n_id 1 1.
Proof.
  intros L [r [_ [_ [_ [N _]]]]].
  pose proof (active _ _ ArbIssue.lanes ArbExec.routes N) as F.
  destruct (DutInput.at_edge _ _ _ _ L) as [d [H [A B]]].
  destruct (B _ _ _ Retire.reset_row) as [z [Z V]]. destruct (bool1 z Z) as [b ->].
  destruct b;[exact (conj Z V)|].
  destruct (Retire.reset_path _ _ false H (eq_trans (A _ _ _ Retire.reset_row) V)) as [_ Off].
  unfold flag,word in F. rewrite Off in F. discriminate.
Qed.
Lemma producer st a ls rs old :
  let xs := ArbResults.outputs_of st a ls rs in
  xs<>[] -> old <> fold_right Z.lor 0 xs ->
  exists l r, In (l,r) (combine ls rs) /\ ArbResults.hit st a l r = true /\
              ArbInteger.result st r <> old.
Proof.
  intros xs N D.
  assert (Exists : existsb (fun z => negb (z =? old)) xs = true).
  { destruct (existsb _ _) eqn:E;[reflexivity|].
    assert (All : forall z, In z xs -> z = old).
    { intros z Z. destruct (Z.eq_dec z old) as [Q|Q];[exact Q|].
      assert (X : existsb (fun z => negb (z =? old)) xs = true).
      { apply existsb_exists. exists z. split;[exact Z|]. now rewrite (proj2 (Z.eqb_neq _ _) Q). }
      congruence. }
    pose proof (ArbProducer.same_value _ _ N All) as Eq.
    destruct xs;[contradiction|]. cbn [ArbIssue.union] in Eq. injection Eq as F. exfalso;apply D;symmetry;exact F. }
  clear N D. apply existsb_exists in Exists as [z [I V]].
  apply negb_true_iff in V. apply Z.eqb_neq in V. unfold xs in I. clear xs.
  induction ls as [|l ls IH] in rs,I |- *;destruct rs as [|r rs];try contradiction.
  cbn [ArbResults.outputs_of] in I.
  assert (J : In z (ArbResults.outputs_of st a ls rs) \/
      (ArbResults.hit st a l r = true /\ ArbInteger.result st r = z)).
  { destruct (ArbResults.hit st a l r);[destruct I as [Q|Q];auto|auto]. }
  destruct J as [J|[J Q]].
  - destruct (IH rs J) as (u & v & K & T). exists u,v. split;[now right|exact T].
  - exists l,r. split;[now left|split;[exact J|now rewrite Q]].
Qed.

Lemma origin env snapshots k : stale env snapshots k ->
  let st := fst (snapshots k) in
  flag st 89879 = false /\
  exists r l route,
    0<r<32 /\ StateNextCondition.winner (fst (snapshots (S k))) r = None /\
    In (l,route) (combine ArbIssue.lanes ArbExec.routes) /\
    let a := last_tag env snapshots r k in a<>0 /\
    ArbResults.hit st a l route = true /\
    ArbInteger.result st route <> ArbReplay.replay snapshots a k.
Proof.
  intros [r [B [W [A [N D]]]]] st.
  destruct (producer st _ ArbIssue.lanes ArbExec.routes _ N D) as (l & q & I & T & X).
  split.
  - unfold ArbResults.hit,ArbKill.keep in T.
    repeat rewrite andb_true_iff in T. apply negb_true_iff. tauto.
  - exists r,l,q. exact (conj B (conj W (conj I (conj A (conj T X))))).
Qed.

Theorem on_trace start env snapshots j :
  DutTrace.legal start env snapshots j ->
  DutTrace.guarded (fst (snapshots j)) (nth 112 assert_ports (0,0)) <->
  (DutTrace.signal (env j) reset_n_id 1 1 ->
    forall t, S (S (S t)) = j -> DutTrace.signal (env (S (S t))) reset_n_id 1 1 ->
      DutTrace.signal (env (S t)) reset_n_id 1 1 ->
      flag (fst (snapshots (S t))) 89879 = false -> ~ stale env snapshots (S t)).
Proof.
  intro L. rewrite (StateNextTimeline.on_trace _ _ _ _ L).
  split.
  - intros H R t E U _ _ D. exact (H R (S t) E U D).
  - intros H R k E U D. subst j.
    pose proof (DutEdge.previous _ _ _ _ (DutEdge.previous _ _ _ _ L)) as P.
    pose proof (live _ _ _ _ P D) as V. destruct k as [|t].
    + destruct P as (m & ins & outs & rows & M & Inp & O & Rows & _ & Reset & _).
      discriminate (Retire.unique _ _ _ _ _ V Reset).
    + exact (H R t eq_refl U V (proj1 (origin _ _ _ D)) D).
Qed.
End StateNextVisible.
