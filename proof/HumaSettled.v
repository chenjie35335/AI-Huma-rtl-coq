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

(* Generated module order: declarations, internal scalar expressions, then
   fetch ports, child inputs, stripped monitors and the reference instance. *)
Definition all_items := items_list CheckerWithAction_Circuit.generated_items.
Definition pre := firstn 542 all_items.
Definition internal := firstn 163 (skipn 542 all_items).
Definition post := skipn 163 (skipn 542 all_items).

Lemma pre_check : forallb bare_decl pre = true.
Proof. vm_compute. reflexivity. Qed.
Lemma internal_check : ordered internal_start internal = true.
Proof. vm_compute. reflexivity. Qed.
Lemma post_check : forallb (is_tail internal_start) post = true.
Proof. vm_compute. reflexivity. Qed.

Lemma partition : all_items = pre ++ internal ++ post.
Proof. unfold pre, internal, post. now rewrite !firstn_skipn. Qed.

Lemma sweep_app d ms xs ys s : sweep d ms (xs ++ ys) s = sweep d ms ys (sweep d ms xs s).
Proof. apply fold_left_app. Qed.

Lemma module_items_step d ms nm ports xs s :
  trsVModuleDecl_IFF d fmapEmpty HMapEmpty ms
    (VModuleDeclAnsi nm VParamPortsNil ports xs) s =
  trsVModuleItems d fmapEmpty HMapEmpty ms xs (fst s,HMapEmpty).
Proof. reflexivity. Qed.

Lemma fixed_sweep d ms m s xs ys zs (ev : IFF -> trsOk IFF) :
  ev = trsVModuleDecl_IFF d fmapEmpty HMapEmpty ms m ->
  (match m with
   | VModuleDeclAnsi _ VParamPortsNil _ items => items_list items
   | _ => [] end) = xs ++ ys ++ zs ->
  (match m with VModuleDeclAnsi _ VParamPortsNil _ _ => true | _ => false end) = true ->
  forallb bare_decl xs = true ->
  ev s = Sret s ->
  fst (sweep d ms (ys++zs) (fst s,HMapEmpty)) = fst s.
Proof.
  intros ->. destruct m as [nm ps ports items]. destruct ps; try discriminate.
  intros P _ D Fix. rewrite module_items_step in Fix.
  pose proof (run_sweep _ _ _ _ _ Fix) as R.
  rewrite P, sweep_app, (decl_sweep _ _ xs _ D) in R.
  exact (f_equal fst R).
Qed.

Lemma checker_fixed children :
  generated_evaluator children =
  trsVModuleDecl_IFF generated_decls fmapEmpty HMapEmpty (child_transitions children)
    generated_module.
Proof. reflexivity. Qed.
Lemma layout :
  (match generated_module with
   | VModuleDeclAnsi _ VParamPortsNil _ items => items_list items
   | _ => [] end) = pre ++ internal ++ post.
Proof. exact partition. Qed.
Lemma no_params :
  (match generated_module with VModuleDeclAnsi _ VParamPortsNil _ _ => true | _ => false end) = true.
Proof. reflexivity. Qed.
Lemma sample_internal children inputs regs s :
  generated_sample children inputs regs s ->
  Forall (settled_assignment (fst (sample_state s))) internal.
Proof.
  intro H.
  refine (ordered_fixed (child_transitions children) internal post internal_start
    (fst (sample_state s)) HMapEmpty internal_check post_check (Nat.le_refl _) (proj1 (proj2 H)) _).
  exact (fixed_sweep generated_decls (child_transitions children) generated_module
    (sample_state s) pre internal post (generated_evaluator children) (checker_fixed children) layout no_params pre_check (proj2 (proj1 H))).
Qed.

Lemma internal_10 : internal = firstn 98 internal ++ items_list items_10 ++ skipn 162 internal.
Proof. reflexivity. Qed.

Lemma sample_items_10 children inputs regs s :
  generated_sample children inputs regs s ->
  Forall (settled_assignment (fst (sample_state s))) (items_list items_10).
Proof.
  intro H. pose proof (sample_internal _ _ _ _ H) as R.
  rewrite internal_10 in R. apply Forall_app in R as [_ R].
  apply Forall_app in R as [R _]. exact R.
Qed.

Lemma connector_settled s xs n :
  Forall (settled_assignment (fst (sample_state s))) (items_list xs) ->
  (n < length (items_list xs))%nat ->
  match connector_at xs n with
  | Some (k,e) => HumaStoreChecker.read s k = HumaStoreChecker.eval s e
  | _ => False
  end.
Proof.
  revert n. induction xs as [i|i xs IH]; intros [|n] H L;
    inversion H as [|a rest A R]; subst; try exact A.
  - exact (False_rect _ (Nat.nlt_0_r _ (proj2 (Nat.succ_lt_mono _ _) L) )).
  - exact (IH n R (proj2 (Nat.succ_lt_mono _ _) L)).
Qed.

Theorem sample_settled children inputs regs s :
  generated_sample children inputs regs s ->
  forall n, (n < 64)%nat -> HumaStoreChecker.settled s n.
Proof.
  intros S n L. exact (connector_settled s items_10 n (sample_items_10 _ _ _ _ S) L).
Qed.

Theorem sample_data_settled children inputs regs s :
  generated_sample children inputs regs s -> data_settled s.
Proof.
  intros S n [_ L]. apply (sample_settled _ _ _ _ S).
  exact (Nat.le_lt_trans _ _ 64 L ltac:(repeat constructor)).
Qed.

Lemma net_connector n xs : net_at n xs = connector_at xs n.
Proof.
  revert n. induction xs; intros [|n]; try reflexivity. exact (IHxs n).
Qed.

Theorem sample_wb_settled children inputs regs s :
  generated_sample children inputs regs s -> wb_settled s.
Proof.
  intros S n x e N L. rewrite net_connector in N.
  assert (B : (n < 64)%nat).
  { destruct L as [[_ U]| ->].
    - exact (Nat.le_lt_trans _ _ 64 U ltac:(repeat constructor)).
    - repeat constructor. }
  pose proof (sample_settled _ _ _ _ S n B) as H.
  unfold HumaStoreChecker.settled in H. now rewrite N in H.
Qed.
Print Assumptions sample_data_settled.
Print Assumptions sample_wb_settled.
