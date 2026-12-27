From Coq Require Import List ZArith Bool PeanoNat Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaWireFrame HumaRefShape.
Import ListNotations.
#[local] Existing Instance HumaWireFrame.native_vids.
#[local] Existing Instance HumaWireFrame.native_vidops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Opaque bound ports_n count_n RV.generated_decls RV.settled_signals.
From Huma Require Import HumaRefSupported HumaRefDecl HumaRefEval HumaRefSweep.
From Huma Require HumaSettled HumaCsrChecker HumaDecodeRead.
Require CheckerWithAction_Verification.
Module CV := CheckerWithAction_Verification.
Local Opaque assigns body vars internal external.
Lemma fixed_sweep d ms m s xs ys (ev : IFF -> trsOk IFF) :
  ev = trsVModuleDecl_IFF d fmapEmpty HMapEmpty ms m ->
  (match m with
   | VModuleDeclAnsi _ VParamPortsNil _ items => items_list items
   | _ => [] end) = xs ++ ys ->
  (match m with VModuleDeclAnsi _ VParamPortsNil _ _ => true | _ => false end) = true ->
  forallb bare_decl xs = true ->
  ev s = Sret s ->
  fst (sweep d ms ys (fst s,HMapEmpty)) = fst s.
Proof.
  intros ->. destruct m as [nm ps ports items]. destruct ps; try discriminate.
  intros P _ D Fix. rewrite HumaSettled.module_items_step in Fix.
  pose proof (run_sweep _ _ _ _ _ Fix) as R.
  rewrite P, HumaSettled.sweep_app, (decl_sweep _ _ xs _ D) in R.
  exact (f_equal fst R).
Qed.
Lemma evaluator children :
  RV.generated_evaluator children =
  trsVModuleDecl_IFF RV.generated_decls fmapEmpty HMapEmpty (RV.child_transitions children)
    RC.generated_module.
Proof. reflexivity. Qed.
Lemma layout :
  (match RC.generated_module with
   | VModuleDeclAnsi _ VParamPortsNil _ items => items_list items
   | _ => [] end) = vars ++ assigns.
Proof. exact body_layout. Qed.
Lemma no_params :
  (match RC.generated_module with VModuleDeclAnsi _ VParamPortsNil _ _ => true | _ => false end) = true.
Proof. reflexivity. Qed.

Lemma sample_drivers children inputs regs s :
  RV.generated_sample children inputs regs s ->
  Forall (settled_assignment (fst (RV.sample_state s))) assigns.
Proof.
  intro H.
  exact (writes_fixed (RV.child_transitions children) assigns (fst (RV.sample_state s)) HMapEmpty
    supported_check ref_unique ref_bounded (proj1 (proj2 H))
    (fixed_sweep RV.generated_decls (RV.child_transitions children) RC.generated_module
    (RV.sample_state s) vars assigns (RV.generated_evaluator children)
    (evaluator children) layout no_params ref_bare (proj2 (proj1 H)))).
Qed.

Lemma item_member n xs i : HumaCsrChecker.item_at n xs = Some i -> In i (items_list xs).
Proof.
  revert n. induction xs as [x|x xs IH]; intros [|n] E; cbn in *;
  try discriminate; try (injection E; now left). right. now apply (IH n).
Qed.
Lemma joined a b : items_list (RC.join_items a b) = items_list a ++ items_list b.
Proof. induction a; cbn; congruence. Qed.
Lemma member_fold prefix last block i :
  In block (prefix ++ [last]) -> In i (items_list block) ->
  In i (items_list (fold_right RC.join_items last prefix)).
Proof.
  induction prefix as [|x prefix IH]; cbn.
  - intros [<-|[]]. auto.
  - intros [<-|M] I; rewrite joined; apply in_or_app; [now left|right; exact (IH M I)].
Qed.
Lemma in_body block i :
  In block HumaDecodeRead.blocks -> In i (items_list block) ->
  In i (items_list RC.generated_items).
Proof.
  let xs := eval unfold RC.generated_items in RC.generated_items in
  lazymatch xs with
  | fold_right RC.join_items ?last ?prefix => exact (member_fold prefix last block i)
  end.
Qed.
Lemma nth_default_member {A} (xs : list A) d b : In d xs -> In (nth b xs d) xs.
Proof.
  intro H. destruct (Nat.lt_ge_cases b (length xs)) as [L|L].
  - now apply nth_In.
  - now rewrite nth_overflow.
Qed.
Lemma block_member b : In (nth b HumaDecodeRead.blocks RC.items_0) HumaDecodeRead.blocks.
Proof. apply nth_default_member. now left. Qed.
Lemma assign_member b n x e :
  HumaCsrChecker.item_at n (nth b HumaDecodeRead.blocks RC.items_0) = Some (HumaCsrChecker.net x e) ->
  In (HumaCsrChecker.net x e) assigns.
Proof.
  intro E. pose proof (in_body _ _ (block_member b) (item_member _ _ _ E)) as M.
  rewrite body_layout, in_app_iff in M. destruct M as [M|M]; [|exact M].
  pose proof (proj1 (forallb_forall _ _) ref_bare _ M) as B. discriminate.
Qed.
Theorem reference_sample_decode children inputs regs s :
  RV.generated_sample children inputs regs s ->
  HumaDecodeRead.decode_settled RV.generated_decls fmapEmpty [] (fst (RV.sample_state s)) HMapEmpty.
Proof.
  intros H b n x e E.
  exact (proj1 (Forall_forall _ _) (sample_drivers children inputs regs s H) _ (assign_member b n x e E)).
Qed.
Theorem checker_sample_decode children inputs regs s :
  CV.generated_sample children inputs regs s ->
  HumaDecodeRead.decode_settled RV.generated_decls fmapEmpty []
    (fst (RV.sample_state (CV.sample_child_1077 s))) HMapEmpty.
Proof.
  intros (_ & _ & _ & ci & cr & _ & _ & C & _).
  exact (reference_sample_decode _ _ _ _ C).
Qed.
Print Assumptions checker_sample_decode.
