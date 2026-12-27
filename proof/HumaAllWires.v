From Coq Require Import List ZArith Bool PeanoNat.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaGuard.
Import ListNotations.
Local Open Scope Z_scope.
From Huma Require Import HumaWireFrame.
#[local] Existing Instance HumaWireFrame.native_vids.
#[local] Existing Instance HumaWireFrame.native_vidops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
From Huma Require Import HumaWires HumaWireEval HumaWireFrame.
From Huma Require Import HumaSweep HumaStoreChecker HumaGprChecker.
Import CheckerWithAction_Circuit.
Local Opaque generated_decls observer_decls.
From Huma Require Import HumaPorts HumaSettled HumaFence.

(* A distinct destination certificate covers the full assignment list,
   including the fields connected to both sides of the child instance. *)
Fixpoint unique_ids (ids : list N) :=
  match ids with
  | [] => true
  | k :: rest => negb (existsb (N.eqb k) rest) && unique_ids rest
  end.

Lemma unique_sound ids : unique_ids (map N.of_nat ids) = true -> NoDup ids.
Proof.
  intro E. apply (NoDup_map_inv N.of_nat). revert E.
  generalize (map N.of_nat ids). intro xs. induction xs as [|x xs IH]; [constructor|].
  intros K. apply andb_true_iff in K as [H R]. apply negb_true_iff in H.
  constructor; [|exact (IH R)].
  intro I. assert (existsb (N.eqb x) xs = true).
  { apply existsb_exists. exists x. now rewrite N.eqb_refl. }
  congruence.
Qed.

Definition allowed (i : @VModuleItem nat) :=
  match assignment i with
  | Some (k,e) => Nat.ltb k checker_bound && supported e
  | None => false
  end.
Definition target (i : @VModuleItem nat) :=
  match assignment i with Some (k,_) => k | _ => checker_bound end.
Definition assignments := firstn 445 (skipn 542 all_items).
Definition observers := firstn 2 (skipn 445 (skipn 542 all_items)).
Definition trailing := observers ++ [child 1077%nat connections_1077].
Lemma all_layout : all_items = pre ++ assignments ++ trailing.
Proof. reflexivity. Qed.
Lemma allowed_check : forallb allowed assignments = true.
Proof. vm_compute. reflexivity. Qed.
Lemma observer_check : forallb (is_tail 0) observers = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ports_check : safe_ports internal_start connections_1077 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma unique_check : NoDup (map target assignments ++ driven connections_1077).
Proof. apply unique_sound. vm_compute. reflexivity. Qed.

Local Opaque trailing driven.
Section CheckerPass.
Variable children : Children.
Local Notation ms := (child_transitions children).
Local Notation run := (sweep generated_decls ms).

Lemma final_frame k s :
  ~ In k (driven connections_1077) -> HMapStrEmpty (fst s) ->
  hfind [HEltVid k] (fst (run trailing s)) = hfind [HEltVid k] (fst s).
Proof. exact (last_frame _ _ _ _ _ 1077%nat _ observer_check ports_check). Qed.

Lemma writes_frame xs k s :
  forallb allowed xs = true ->
  ~ In k (map target xs ++ driven connections_1077) ->
  HMapStrEmpty (fst s) ->
  hfind [HEltVid k] (fst (run (xs ++ trailing) s)) = hfind [HEltVid k] (fst s).
Proof.
  revert s. induction xs as [|i xs IH]; intros s O T F.
  - exact (final_frame _ _ T F).
  - apply andb_true_iff in O as [C R]. unfold allowed in C.
    destruct (assignment i) as [[j e]|] eqn:E; [|discriminate].
    apply assignment_exact in E. subst i.
    cbn [map app target assignment drive] in T.
    assert (N : ~ In k (map target xs ++ driven connections_1077)) by (intro B; apply T; right; exact B).
    rewrite <- app_comm_cons, sweep_cons.
    rewrite drive_step. match goal with |- context [match ?q with Some _ => _ | None => _ end] => destruct q end.
    2: exact (IH _ R N F).
    match goal with |- context [match ?q with Sret _ => _ | Fail _ => _ end] => destruct q end.
    2: exact (IH _ R N F).
    rewrite (IH _ R N) by (apply hmergeR_HMapStrEmpty; [exact F|exact I]).
    cbn [fst]. rewrite hmergeR_hfind by (try assumption;exact I).
    cbn [hfind hmove haccessO haccessV].
    match goal with |- context [if ?b then _ else _] => destruct b eqn:D end; [|reflexivity].
    apply vid_eqb_eq in D. subst. elim T. now left.
Qed.

Lemma writes_fixed xs s p :
  forallb allowed xs = true ->
  NoDup (map target xs ++ driven connections_1077) ->
  settled_defined s = true ->
  fst (run (xs++trailing) (s,p)) = s ->
  Forall (settled_assignment s) xs.
Proof.
  induction xs as [|i xs IH]; intros O T S Fix; [constructor|].
  apply andb_true_iff in O as [C R]. unfold allowed in C.
  destruct (assignment i) as [[j e]|] eqn:E; [|discriminate].
  apply assignment_exact in E. subst i. apply andb_true_iff in C as [L H].
  apply Nat.ltb_lt in L.
  cbn [map app target assignment drive] in T. inversion T as [|a rest N U]; subst.
  destruct (checker_eval s e S H) as [v [Eval Obs]].
  pose proof (checker_declared _ j (or_introl eq_refl) L) as D.
  rewrite <- app_comm_cons, sweep_cons, drive_step in Fix. cbn [fst snd] in Fix.
  match type of Fix with context [match ?q with Some _ => _ | None => _ end] =>
    destruct q eqn:Q end; [|exact (False_rect _ (D Q))].
  match type of Fix with context [match ?q with Sret _ => _ | Fail _ => _ end] =>
    assert (Read : q = Sret v) by exact Eval; rewrite Read in Fix end.
  pose proof (shape_flat s S) as F.
  assert (Y : hfind [HEltVid j] s = Some v).
  { pose proof (writes_frame xs j (hmergeR s (HMapStr [(j,v)]),p)
       R N (hmergeR_HMapStrEmpty s (HMapStr [(j,v)]) F I)) as P.
    refine (eq_trans (f_equal (hfind [HEltVid j]) (eq_sym Fix)) (eq_trans P _)). cbn [fst]. rewrite hmergeR_hfind by (try assumption;exact I).
    cbn [hfind hmove haccessO haccessV]. now rewrite vid_eqb_refl. }
  constructor.
  - cbn [settled_assignment assignment drive].
    rewrite checker_read by (try exact L; right; reflexivity).
    transitivity (Sret v : trsOk State); [|exact (eq_sym Obs)].
    unfold sfind. match goal with |- context [match ?q with Some _ => _ | None => _ end] =>
      assert (A: q = Some v) by exact Y; now rewrite A end.
  - apply (IH R U S).
    exact (eq_trans (f_equal (fun s0 => fst (run (xs++trailing) (s0,p)))
      (eq_sym (same_update _ _ _ S Y))) Fix).
Qed.
End CheckerPass.

Theorem sample_assignments children inputs regs s :
  generated_sample children inputs regs s ->
  Forall (settled_assignment (fst (sample_state s))) assignments.
Proof.
  intro H. refine (writes_fixed children assignments _ HMapEmpty allowed_check unique_check (proj1 (proj2 H)) _).
  exact (fixed_sweep generated_decls (child_transitions children) generated_module
    (sample_state s) pre assignments trailing (generated_evaluator children)
    (checker_fixed children) all_layout no_params pre_check (proj2 (proj1 H))).
Qed.

Lemma assignments_11 :
  assignments = firstn 162 assignments ++ items_list items_11 ++ skipn 226 assignments.
Proof. reflexivity. Qed.

Theorem sample_items_11 children inputs regs s :
  generated_sample children inputs regs s ->
  forall n, (n < 64)%nat -> fence_settled s items_11 n.
Proof.
  intros S n L. pose proof (sample_assignments _ _ _ _ S) as H.
  rewrite assignments_11 in H. apply Forall_app in H as [_ H].
  apply Forall_app in H as [H _]. exact (connector_settled s items_11 n H L).
Qed.

Corollary sample_fetch_glue children inputs regs s :
  generated_sample children inputs regs s ->
  forall n, In n [1;3;5;7;9]%nat -> fence_settled s items_11 n.
Proof.
  intros S n H. apply (sample_items_11 _ _ _ _ S).
  destruct H as [<-|[<-|[<-|[<-|[<-|[]]]]]]; repeat constructor.
Qed.
Print Assumptions sample_fetch_glue.
