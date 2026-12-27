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
From Huma Require Import HumaDutStateNextOverwrite HumaDutStateNextRefine
  HumaDutArb HumaDutArbEnable HumaDutArbTable HumaDutArbIssue HumaDutArbExec HumaDutArbResults.
Module StateNextCollision.
Import StateNextPlan StateNextCondition StateNextHistory StateNextRefine StateNextOverwrite.
Local Opaque PrfUpdate.rows ArbResults.results Arb.write.
Lemma running start env snapshots j :
  DutTrace.legal start env snapshots j -> DutTrace.signal (env j) reset_n_id 1 1 ->
  flag (fst (snapshots j)) PhysicalGuard.running = true.
Proof.
  intros L [_ R]. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [W _]]].
  destruct (Retire.reset_path _ _ true H (eq_trans (W _ _ _ Retire.reset_row) R)) as [_ Q].
  unfold flag,word. rewrite Q. reflexivity.
Qed.
Lemma update d st a :
  observed d st -> flag st PhysicalGuard.running = true ->
  0 <= a < 128 -> a <> 0 ->
  ((touched st a /\ PrfBank.architectural st a <> PrfUpdate.read st a) <->
    (exists z, Arb.write st a = Some z /\ PrfBank.architectural st a <> z)).
Proof.
  intros H Run B A.
  assert (N : (Z.to_nat a < List.length PrfUpdate.rows)%nat).
  { change (Z.to_nat a < 128)%nat. lia. }
  apply nth_error_Some in N.
  destruct (nth_error PrfUpdate.rows (Z.to_nat a)) as [r|] eqn:E;[|contradiction].
  destruct (ArbTable.circuit a r B E) as [ps W].
  pose proof (proj1 (Forall_forall _ _) PrfUpdate.checked _ (nth_error_In _ _ E)) as C.
  rewrite <- (ArbEnable.exact_write _ _ H _ _ _ B C W).
  unfold PrfHistory.port,touched,PrfUpdate.read,PrfBank.architectural,PrfBank.read.
  rewrite Run,(proj2 (Z.eqb_neq _ _) A),PrfUpdate.layout.
  rewrite (nth_error_nth _ _ false (map_nth_error (writing st) _ _ E)),
    (nth_error_nth _ _ 0 (map_nth_error (PrfEdge.old st) _ _ E)),
    (nth_error_nth _ _ 0 (map_nth_error (PrfEdge.update st) _ _ E)).
  unfold writing,PrfEdge.update. destruct (flag st (id (PrfEdge.enable r))).
  - split.
    + intros [_ D]. eexists. split;[reflexivity|exact D].
    + intros [z [V D]]. injection V as ->. auto.
  - split;[intros [[_ V] _]|intros [z [V _]]];discriminate.
Qed.

(* Results sampled at k reach the physical write ports at S k. Distinct
   producers of the same tag are merged using the actual wired OR. *)
Definition collision before st := exists y, In y paths /\
  winner st (regno (fst y)) = None /\
  let a := physical st (snd y) in
  a <> 0 /\ ArbResults.results before a <> [] /\
  lookup st (snd y) <> fold_right Z.lor 0 (ArbResults.results before a).

Lemma correspondence start env snapshots k y :
  DutTrace.legal start env snapshots (S k) -> DutTrace.signal (env (S k)) reset_n_id 1 1 ->
  In y paths ->
  let before := fst (snapshots k) in let st := fst (snapshots (S k)) in
  let a := physical st (snd y) in
  (touched st a /\ lookup st (snd y) <> PrfUpdate.read st a <->
    a <> 0 /\ ArbResults.results before a <> [] /\
      lookup st (snd y) <> fold_right Z.lor 0 (ArbResults.results before a)).
Proof.
  intros L R I before st a. destruct (position _ I) as [_ [Tag _]].
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [e J].
  pose proof (running _ _ _ _ L R) as U. fold st in H,U. fold before in J.
  destruct (Z.eq_dec a 0) as [Z|A];[split;[intros [[N _] _]|intros [N _]];contradiction|].
  assert (B : 0 <= a < 128).
  { unfold a,physical,word. destruct (typed _ _ H _ _ _ _ Tag) as [_ [v [Bound Pin]]].
    rewrite Pin. exact Bound. }
  assert (E : Arb.write st a = ArbIssue.union (ArbResults.results before a)).
  { unfold st. rewrite (ArbIssue.on_trace _ _ _ _ _ L A). fold st before. rewrite U.
    unfold ArbIssue.issue. rewrite (ArbResults.bus _ _ _ _ _ J ArbExec.routes_checked). reflexivity. }
  unfold lookup. fold a. rewrite (update _ _ _ H U B A),E.
  destruct (ArbResults.results before a) as [|v vs];cbn [ArbIssue.union].
  - split;[intros [z [F _]];discriminate|intros [_ [F _]];contradiction].
  - split.
    + intros [z [F D]]. injection F as <-. split;[exact A|split;[discriminate|exact D]].
    + intros [_ [_ D]]. eexists. split;[reflexivity|exact D].
Qed.

Theorem on_trace start env snapshots j :
  DutTrace.legal start env snapshots j ->
  DutTrace.guarded (fst (snapshots j)) (nth 112 assert_ports (0,0)) <->
  (DutTrace.signal (env j) reset_n_id 1 1 ->
    forall k, S (S k) = j -> DutTrace.signal (env (S k)) reset_n_id 1 1 ->
      ~ collision (fst (snapshots k)) (fst (snapshots (S k)))).
Proof.
  intro L. rewrite (StateNextOverwrite.on_trace _ _ _ _ L).
  split.
  - intros H U k E R [y [I [W D]]]. subst j. apply (H U (S k) eq_refl R).
    exists y. split;[exact I|]. split;[exact W|].
    exact (proj2 (correspondence _ _ _ _ y (DutEdge.previous _ _ _ _ L) R I) D).
  - intros H U [|k] E R [y [I [W D]]];subst j.
    + destruct L as (m & ins & outs & rows & M & Inp & O & Rows & _ & Reset & _).
      discriminate (Retire.unique _ _ _ _ _ R Reset).
    + apply (H U k eq_refl R). exists y. split;[exact I|]. split;[exact W|].
      exact (proj1 (correspondence _ _ _ _ y (DutEdge.previous _ _ _ _ L) R I) D).
Qed.
End StateNextCollision.
