(* The lane contracts can discharge their checker-internal frame obligations
   using the same sample as the final observer theorem. *)
From Coq Require Import List Lia.
From Huma Require Import HumaGuard HumaWireFrame HumaSweep HumaSettled
                         HumaStoreChecker HumaReadPins HumaFence HumaWalkChecker.
Import CheckerWithAction_Circuit.
Local Opaque observer_decls generated_decls.
Local Open Scope nat_scope.

Section Settled.
Context (children : Children) (inputs regs : @Semantics.State HumaGuard.native_vids) (s : Sample).
Hypothesis Run : generated_sample children inputs regs s.

Theorem sample_source_settled : source_settled s.
Proof. intros n L. exact (sample_settled _ _ _ _ Run n ltac:(lia)). Qed.

Lemma internal_8 : internal = skipn 30 (items_list items_8) ++ skipn 34 internal.
Proof. reflexivity. Qed.

Lemma sample_fence_settled n :
  30 <= n < 64 -> fence_settled s items_8 n.
Proof.
  intro L. pose proof (sample_internal _ _ _ _ Run) as H.
  rewrite internal_8 in H. apply Forall_app in H as [H _].
  assert (M : forall xs i j, (j <= i < length (items_list xs)) ->
    Forall (settled_assignment (fst (sample_state s))) (skipn j (items_list xs)) ->
    fence_settled s xs i).
  { intros xs i j. revert i j.
    induction xs as [x|x xs IH]; intros [|i] [|j] B E;
      cbn [items_list length] in B; try lia.
    all: cbn [items_list skipn] in E; try (inversion E; subst; assumption).
    - inversion E; subst. exact (IH i 0 ltac:(lia) ltac:(assumption)).
    - exact (IH i j ltac:(lia) E). }
  exact (M items_8 n 30 L H).
Qed.

Theorem sample_walk_settled : walk_settled s.
Proof. intros n L. exact (sample_fence_settled n ltac:(lia)). Qed.

Lemma sample_fence_settled_10 n :
  n < 64 -> fence_settled s items_10 n.
Proof. exact (sample_settled _ _ _ _ Run n). Qed.
End Settled.
