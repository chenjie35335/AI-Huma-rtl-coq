From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaGuard HumaWireFrame HumaWires HumaWireEval HumaSweep HumaSettled HumaPorts HumaAllWires.
Import ListNotations.
#[local] Existing Instance HumaWireFrame.native_vids.
#[local] Existing Instance HumaWireFrame.native_vidops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Opaque generated_decls observer_decls checker_bound internal_start.
From Huma Require Import HumaRefOutputs.
Lemma stable_combinational children xs s p :
  forallb allowed xs = true -> settled_defined s = true ->
  Forall (settled_assignment s) xs ->
  sweep generated_decls (child_transitions children) xs (s,p) = (s,p).
Proof.
  intros A S V. induction V as [|i xs E V IH]; [reflexivity|].
  apply andb_true_iff in A as [C R]. unfold allowed in C.
  destruct (assignment i) as [[j e]|] eqn:X; [|discriminate].
  apply assignment_exact in X. subst i. apply andb_true_iff in C as [L H].
  apply Nat.ltb_lt in L.
  destruct (checker_eval s e S H) as [v [Eval Obs]].
  cbn [settled_assignment assignment drive] in E.
  rewrite checker_read in E by (try exact L; right; reflexivity).
  assert (Y : hfind [HEltVid j] s = Some v).
  { pose proof (eq_trans E Obs) as Z. unfold sfind in Z.
    match type of Z with context [match ?q with Some _ => _ | None => _ end] =>
      change (q = Some v); destruct q; now inversion Z end. }
  rewrite sweep_cons, drive_step. cbn [fst snd].
  match goal with |- context [match ?q with Some _ => _ | None => _ end] =>
    destruct q end; [|exact (IH R)].
  match goal with |- context [match ?q with Sret _ => _ | Fail _ => _ end] =>
    assert (Read : q = Sret v) by exact Eval; rewrite Read end.
  exact (eq_trans (f_equal (fun st => sweep generated_decls (child_transitions children) xs (st,p))
    (same_update _ _ _ S Y)) (IH R)).
Qed.

Lemma stable_observers d0 ms xs s p :
  forallb (is_tail 0) xs = true -> settled_defined s = true ->
  fst (sweep d0 ms xs (s,p)) = s.
Proof.
  revert p. induction xs as [|i xs IH]; intros p T S; [reflexivity|].
  apply andb_true_iff in T as [A B].
  destruct (tail_step d0 ms (s,p) 0 i A) as [u [L E]].
  assert (M : hmergeR s u = s).
  { destruct u as [| | |ls]; try contradiction; [apply hmergeR_empty|].
    cbn [below] in L. destruct ls; [|inversion L; lia].
    destruct (checker_available _ 0 S (ltac:(apply Nat.ltb_lt; vm_compute; reflexivity))) as [v D].
    apply andb_true_iff in S as [U _]. destruct s; try discriminate.
    apply hmergeR_absorbed; [now apply shape_unique|contradiction]. }
  unfold sweep. cbn [fold_left]. destruct (step d0 ms i (s,p)) as [st pp]. cbn [fst] in E.
  assert (Z : st = s) by exact (eq_trans E M). rewrite Z. exact (IH pp B S).
Qed.

Local Opaque assignments observers connections_1077.
Lemma final_step d0 ms s xs ys i :
  sweep d0 ms xs (s,HMapEmpty) = (s,HMapEmpty) ->
  fst (sweep d0 ms ys (s,HMapEmpty)) = s ->
  fst (sweep d0 ms (xs ++ ys ++ [i]) (s,HMapEmpty)) = s ->
  exists p, fst (step d0 ms i (s,p)) = s.
Proof.
  intros A B Q. rewrite sweep_app, A, sweep_app in Q.
  destruct (sweep d0 ms ys (s,HMapEmpty)) as [st p]. cbn [fst] in B. subst st.
  exists p. exact Q.
Qed.
Lemma child_stable children inputs regs s :
  generated_sample children inputs regs s ->
  exists p, fst (step generated_decls (child_transitions children)
    (child 1077 connections_1077) (fst (sample_state s),p)) = fst (sample_state s).
Proof.
  intro H.
  pose proof (fixed_sweep generated_decls (child_transitions children) CheckerWithAction_Circuit.generated_module
    (sample_state s) pre assignments trailing (generated_evaluator children)
    (checker_fixed children) all_layout no_params pre_check (proj2 (proj1 H))) as Q.
  exact (final_step generated_decls (child_transitions children) (fst (sample_state s))
    assignments observers (child 1077 connections_1077)
    (stable_combinational children assignments (fst (sample_state s)) HMapEmpty allowed_check
      (proj1 (proj2 H)) (sample_assignments children inputs regs s H))
    (stable_observers generated_decls (child_transitions children) observers (fst (sample_state s))
      HMapEmpty observer_check (proj1 (proj2 H))) Q).
Qed.

Lemma reapply_child (decl : State) (ms : MTrss) m ps iid st p ins regs a o u inslist os :
  ms 1 = (Sret m : trsOk MTrs) ->
  mtrs_input_vids m = inslist -> mtrs_output_vids m = os ->
  trsVModuleInsMTrsInputs decl fmapEmpty [] st inslist ps HMapEmpty = Sret ins ->
  sfind iid st = Sret regs ->
  mtrs_func m ins regs = (a,o) ->
  trsVModuleInsMTrsOutputs decl fmapEmpty HMapEmpty [] st os ps o = Sret u ->
  fst (step decl ms (child iid ps) (st,p)) = st ->
  hmergeR st u = st.
Proof.
  intros M I O E F G U Q.
  unfold step, child, trsVModuleItem, trsVNonPortModuleItem,
    trsVModuleOrGenerateItem, trsVModuleIns in Q.
  rewrite M in Q. unfold trsVModuleInsMTrs in Q. cbn [fst] in Q. rewrite I, O, E in Q.
  unfold sfind in F. unfold liftToSF in Q. cbn [app] in Q.
  destruct (hfind [HEltVid iid] st) eqn:Z; [|discriminate].
  injection F as ->. rewrite G in Q. cbn [snd] in Q.
  now rewrite U in Q.
Qed.

Module RV := RiscvTrans_Verification.
Local Opaque RV.generated_inputs RV.generated_outputs RV.generated_decls.
Definition ref_snapshot s := fst (RV.sample_state (sample_child_1077 s)).
Lemma outputs_stable children inputs regs s :
  generated_sample children inputs regs s ->
  exists u, image RV.generated_outputs (@hfilter HumaWireFrame.native_vids HumaWireFrame.native_vidops RV.generated_outputs (ref_snapshot s))
     (bindings connections_1077) u /\ hmergeR (fst (sample_state s)) u = fst (sample_state s).
Proof.
  intro H. destruct (child_stable _ _ _ _ H) as [p P].
  destruct H as (_ & _ & _ & ci & cr & I & F & _ & T).
  destruct (ports_image (fst (sample_state s)) RV.generated_outputs
     (@hfilter HumaWireFrame.native_vids HumaWireFrame.native_vidops RV.generated_outputs (ref_snapshot s)) connections_1077 ports_check distinct_destinations)
     as [u [U A]].
  exists u. split; [exact A|].
  exact (reapply_child d (child_transitions children)
    (RV.implementation_transition (module_1 children)) connections_1077 1077 (fst (sample_state s))
    p ci cr (snd (RV.sample_state (sample_child_1077 s))) (@hfilter HumaWireFrame.native_vids HumaWireFrame.native_vidops RV.generated_outputs (ref_snapshot s))
    u RV.generated_inputs RV.generated_outputs eq_refl
    (mtrsof_mtrs_input (RV.implementation_certificate (module_1 children)))
    (mtrsof_mtrs_output (RV.implementation_certificate (module_1 children))) I F T U P).
Qed.
