(* On reset or on an invalid lane no architectural correspondence is
   necessary. Verify all actual guard expressions by following AND inputs
   and continuous assignments in the elaborated checker. *)
From Coq Require Import List Bool ZArith.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaGuard HumaChecker HumaWireFrame HumaSweep HumaDecodeRead.
Import ListNotations.
#[local] Existing Instance HumaWireFrame.native_vids.
#[local] Existing Instance HumaWireFrame.native_vidops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Opaque observer_decls generated_decls wfind.

Definition base_test reset (e : @VExpr nat) :=
  match e with
  | VExprId k => negb reset && Nat.eqb k w_io_instCommit_valid
  | VExprUniOp VUniNeg (VExprId k) => reset && Nat.eqb k w_reset
  | _ => false
  end.
Fixpoint disabled reset (xs : list (@VModuleItem nat)) fuel (e : @VExpr nat) :=
  match fuel with
  | O => false
  | S n => base_test reset e ||
    match e with
    | VExprBinOp VBinBAnd a b => disabled reset xs n a || disabled reset xs n b
    | VExprId k =>
        existsb (fun i => match assignment i with
                    | Some (j,rhs) => if Nat.eqb k j then disabled reset xs n rhs else false
                    | None => false
                    end) xs
    | _ => false
    end
  end.

Section Eval.
Variable st : State.
Variable xs : list (@VModuleItem nat).
Hypothesis Fixed : Forall (settled_assignment st) xs.
Let ev := evalExpr observer_decls fmapEmpty [] st HMapEmpty.
Definition quiet e := forall v, ev e = Sret v -> sz_is_zero (hbits v) = true.
Definition idle_pin (reset : bool) :=
  if reset then ev (VExprId w_reset) = Sret (HMapBits (Build_SZ 1 1 false))
  else ev (VExprId w_io_instCommit_valid) = Sret (HMapBits (Build_SZ 0 1 false)).

Lemma base_quiet r e : idle_pin r -> base_test r e = true -> quiet e.
Proof.
  intros P T. unfold base_test in T.
  destruct e; try discriminate T.
  - apply andb_true_iff in T as [R K]. apply Nat.eqb_eq in K. subst.
    destruct r; [discriminate R|]. unfold idle_pin in P.
    intros v E. rewrite P in E. injection E as <-. reflexivity.
  - match goal with op : VUniOp |- _ => destruct op end; try discriminate T.
    destruct e; try discriminate T.
    apply andb_true_iff in T as [R K]. apply Nat.eqb_eq in K. subst.
    unfold idle_pin in P. intros v E. unfold ev in E,P.
    cbn [evalExpr] in E,P. rewrite P in E. injection E as <-. reflexivity.
Qed.

Lemma and_quiet a b : quiet a \/ quiet b -> quiet (VExprBinOp VBinBAnd a b).
Proof.
  intros H v E. unfold ev in E. cbn [evalExpr sfbits] in E.
  fold ev in E. destruct (ev a) as [x|] eqn:A; [|discriminate E].
  destruct (ev b) as [y|] eqn:B; [|discriminate E].
  injection E as <-. apply and_zero.
  destruct H as [H|H]; [left; exact (H _ A)|right; exact (H _ B)].
Qed.

Lemma disabled_quiet r n e : idle_pin r -> disabled r xs n e = true -> quiet e.
Proof.
  intro P. revert e. induction n as [|n IH]; intros e H; [discriminate H|].
  cbn [disabled] in H. apply orb_true_iff in H as [B|H].
  { exact (base_quiet r e P B). }
  destruct e; try discriminate H.
  - apply existsb_exists in H as [i [I E]].
    pose proof (proj1 (Forall_forall _ _) Fixed i I) as W.
    unfold settled_assignment in W.
    destruct (assignment i) as [[k rhs]|] eqn:F; [|discriminate E].
    destruct (Nat.eqb _ k) eqn:K; [|discriminate E]. apply Nat.eqb_eq in K. subst.
    intros v V. apply (IH rhs E v). unfold ev. rewrite <- W. exact V.
  - match goal with op : VBinOp |- _ => destruct op end; try discriminate H. apply and_quiet.
    apply orb_true_iff in H. now destruct H as [H|H]; [left|right]; apply IH.
Qed.
End Eval.

From Huma Require Import HumaSettled.
Definition inactive_check (r : bool) (stmt : @VStatementItem nat) :=
  match stmt with
  | VStatementCond g (Some (VStatementItemBlockingAssignNormal (VExprId _) _)) None =>
      disabled r internal 6 g
  | _ => false
  end.

Lemma all_inactive r : forallb (inactive_check r) assertion_body = true.
Proof. destruct r; vm_compute; reflexivity. Qed.

Lemma inactive_sound st r stmt :
  Forall (settled_assignment st) internal ->
  idle_pin st r -> inactive_check r stmt = true ->
  guarded_stmt observer_decls st stmt.
Proof.
  intros F P H. unfold inactive_check in H.
  repeat match type of H with
  | context [match ?x with _ => _ end] => destruct x; try discriminate H
  end.
  intros g v G _ Enabled.
  pose proof (disabled_quiet st internal F r 6 _ P H g G) as Z.
  exact (False_rect _ (Bool.diff_true_false (eq_trans (eq_sym Z) Enabled))).
Qed.

Theorem idle_guarded children inputs registers s r :
  generated_sample children inputs registers s ->
  idle_pin (fst (sample_state s)) r -> HumaAllGuarded s.
Proof.
  intros Run P i Bound. unfold HumaGuarded.
  destruct (nth_error assertion_body i) as [stmt|] eqn:E.
  - apply (inactive_sound _ r stmt (sample_internal _ _ _ _ Run) P).
    exact (proj1 (forallb_forall _ _) (all_inactive r) stmt (nth_error_In _ _ E)).
  - apply nth_error_None in E.
    change (71 <= i)%nat in E. exact (False_rect _ (Nat.lt_irrefl _ (Nat.le_lt_trans _ _ _ E Bound))).
Qed.

From Coq Require Import Lia.
From Huma Require Import HumaWireEval HumaWires.
Definition level st k (b : bool) :=
  evalExpr observer_decls fmapEmpty [] st HMapEmpty (VExprId k) =
    Sret (HMapBits (Build_SZ (Z.b2z b) 1 false)).
Definition reporting s :=
  level (fst (sample_state s)) w_reset false /\
  level (fst (sample_state s)) w_io_instCommit_valid true.

Lemma pin_level st k :
  settled_defined st = true ->
  (k = w_reset \/ k = w_io_instCommit_valid) ->
  level st k false \/ level st k true.
Proof.
  intros D K.
  assert (M : In (ScalarSignal k 1) settled_signals).
  { apply nth_error_In with k. destruct K as [-> | ->]; reflexivity. }
  assert (B : (k < checker_bound)%nat).
  { destruct K as [-> | ->]; apply Nat.ltb_lt; reflexivity. }
  apply andb_true_iff in D as [_ D].
  pose proof (proj1 (forallb_forall _ _) D _ M) as F.
  change (bits_defined false 1 (sfind k st) = true) in F.
  pose proof (checker_read st k observer_decls (or_intror eq_refl) B) as E.
  match type of F with context [bits_defined _ _ ?term] => destruct term as [v|] eqn:V end; [|discriminate F].
  destruct v as [|[z w sign]| |]; try discriminate F.
  unfold bits_defined in F. cbn [zof szof snof] in F.
  rewrite !andb_true_iff in F. destruct F as [[[W S] L] H].
  apply Z.eqb_eq in W. destruct sign; [discriminate S|].
  apply Z.leb_le in L. apply Z.ltb_lt in H. subst w.
  assert ((z = 0 \/ z = 1)%Z) by lia.
  destruct H0 as [-> | ->]; [left|right]; exact (eq_trans E V).
Qed.

Theorem sample_cases children inputs regs s :
  generated_sample children inputs regs s ->
  reporting s \/ HumaAllGuarded s.
Proof.
  intro Run. pose proof (proj1 (proj2 Run)) as D.
  destruct (pin_level _ _ D (or_introl eq_refl)) as [N|R].
  - destruct (pin_level _ _ D (or_intror eq_refl)) as [B|V].
    + right. exact (idle_guarded _ _ _ _ false Run B).
    + left. exact (conj N V).
  - right. exact (idle_guarded _ _ _ _ true Run R).
Qed.
Print Assumptions sample_cases.
