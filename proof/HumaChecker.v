From Coq Require Import List ZArith Bool PeanoNat.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaGuard.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Instance native_vids : vid_t_c := {| vid_t := nat |}.
#[local] Instance native_vidops : vid_ops := {| vid_eq_dec := Nat.eq_dec |}.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.

(* Observer writes occupy fresh slots above every circuit wire.  An inactive
   conditional can emit an empty update.  The prelude initializes every bit. *)
Definition condition_slot (s : @VStatementItem nat) :=
  match s with
  | VStatementCond _ (Some (VStatementItemBlockingAssignNormal (VExprId k) _)) None => k
  | _ => O
  end.

Section Frame.
Variable wanted : nat -> Prop.
Variable base : nat.

Definition field_ok (kv : nat * State) :=
  (base <= fst kv)%nat /\
  match snd kv with HMapBits b => wanted (fst kv) -> zof b = 1 | _ => True end.

Definition updates_ok (u : State) : Prop :=
  match u with
  | HMapEmpty => True
  | HMapStr fs => Forall field_ok fs
  | _ => False
  end.

Lemma merge_ok u v : updates_ok u -> updates_ok v -> updates_ok (hupds u v).
Proof.
  destruct u as [| | |xs], v as [| | |ys]; cbn [updates_ok hupds];
    intros U V; try contradiction; auto.
  unfold hbinUStr. apply Forall_app. split.
  - induction U as [|[k x] xs [Hk Hx] U IH]; cbn [hbinUStr1]; constructor; auto.
    destruct (find _ _) as [[j y]|] eqn:E.
    + apply find_some in E as [E Eq].
      cbn in Eq. apply vid_eqb_eq in Eq. subst j.
      apply (proj1 (Forall_forall _ _) V) in E as [_ Hy].
      split; [assumption|]. destruct x,y; cbn in *; auto.
    + split; assumption.
  - apply Forall_forall. intros kv Hkv.
    apply filter_In in Hkv as [Hkv _]. exact (proj1 (Forall_forall _ _) V kv Hkv).
Qed.

Lemma read_low u k :
  updates_ok u -> (k < base)%nat -> hfind [HEltVid k] u = None.
Proof.
  destruct u as [| | |xs]; cbn [updates_ok]; intros U Hk; try contradiction; auto.
  cbn [hfind hmove haccessO].
  induction U as [|[j x] xs [Hj _] U IH]; [reflexivity|].
  cbn [haccessV]. destruct (@vid_eqb native_vids native_vidops k j) eqn:E; auto.
  apply vid_eqb_eq in E. subst j. exact (False_rect _ (Nat.lt_irrefl k (Nat.lt_le_trans _ _ _ Hk Hj))).
Qed.

Lemma read_one u k b :
  updates_ok u -> sfind k u = Sret (HMapBits b) -> wanted k -> zof b = 1.
Proof.
  destruct u as [| | |xs]; cbn [updates_ok]; intros U E; try contradiction; try discriminate.
  unfold sfind in E. cbn [hfind hmove haccessO] in E.
  induction U as [|[j x] xs [_ Hx] U IH]; [discriminate|].
  cbn [haccessV] in E. destruct (@vid_eqb native_vids native_vidops k j) eqn:Eq; auto.
  apply vid_eqb_eq in Eq. subst j. inversion E; subst. exact Hx.
Qed.

Fixpoint low (e : @VExpr nat) : bool :=
  match e with
  | VExprId k => Nat.ltb k base
  | VExprPriLiteral _ => true
  | VExprBinOp _ a b => low a && low b
  | VExprUniOp _ a => low a
  | VExprPriSelectConstRange a b c => low a && low b && low c
  | _ => false
  end.

Variables d st : State.
Local Notation ev := (evalExpr d fmapEmpty nil st).

Lemma eval_low u e : updates_ok u -> low e = true -> ev u e = ev HMapEmpty e.
Proof.
  intros U. induction e; cbn [low evalExpr]; intros L; try discriminate; auto.
  { unfold wfind, declfind. cbn [hpos].
    destruct (haccessO d n) eqn:E; cbn [liftToSF]; auto.
    unfold hfind2. rewrite read_low by (auto; now apply Nat.ltb_lt). reflexivity. }
  all: repeat match goal with
       | H : _ && _ = true |- _ => apply Bool.andb_true_iff in H as [? ?]
       end.
  all: repeat match goal with
       | IH : low ?a = true -> _ = _, H : low ?a = true |- _ => rewrite (IH H); clear IH
       end; reflexivity.
Qed.
Local Notation run :=
  (trsVStatementItem d fmapEmpty HMapEmpty nil st true).
Definition good_stmt (s : @VStatementItem nat) :=
  forall u out, updates_ok u -> run s u = Sret out -> updates_ok (fst (fst out)).

Lemma good_block ss : Forall good_stmt ss -> good_stmt (VStatementSeqBlock ss).
Proof.
  unfold good_stmt. intros All. induction All as [|s ss G All IH].
  - intros u out U H. inversion H. exact I.
  - intros u out U H.
    cbn [trsVStatementItem iterate_update] in H.
    destruct (run s u) as [r|] eqn:E; [|discriminate].
    specialize (G _ _ U E).
    cbn [trsVStatementItem] in IH.
    match type of H with context [match ?q with Sret _ => _ | Fail _ => _ end] => destruct q as [t|] eqn:F end; [|discriminate].
    inversion H; subst. exact (merge_ok _ _ G (IH _ _ (merge_ok _ _ U G) F)).
Qed.

Definition is_default (s : @VStatementItem nat) :=
  match s with
  | VStatementItemBlockingAssignNormal (VExprId k) (VExprPriLiteral p) =>
      Nat.leb base k && Z.eqb (zof (hbits (evalPriLiteral p))) 1
  | _ => false
  end.
Definition is_check (s : @VStatementItem nat) :=
  match s with
  | VStatementCond g (Some (VStatementItemBlockingAssignNormal (VExprId k) e)) None =>
      Nat.leb base k && low g && low e
  | _ => false
  end.

Lemma good_default s : is_default s = true -> good_stmt s.
Proof.
  destruct s; try discriminate.
  match goal with |- context [VStatementItemBlockingAssignNormal ?lhs ?rhs] =>
    destruct lhs; try discriminate; destruct rhs; try discriminate end.
  cbn [is_default]. intros C u out U H.
  apply andb_true_iff in C as [K B]. apply Nat.leb_le in K. apply Z.eqb_eq in B.
  cbn [trsVStatementItem lvposfind] in H. unfold declfind, ctxEval, ctxfind in H. cbn [hpos] in H.
  destruct (haccessO d n) eqn:E; [|discriminate].
  cbn [liftToSF ctxEval evalExpr ctxfind hfind hmove haccessO trsVAssignV trsVAssignVPos hsingle] in H.
  inversion H; subst. constructor; [|constructor].
  split; [exact K|]. destruct (evalPriLiteral _) eqn:D; cbn in *; auto.
Qed.

Lemma good_check s : is_check s = true -> (wanted (condition_slot s) -> guarded_stmt d st s) -> good_stmt s.
Proof.
  destruct s; try discriminate.
  match goal with |- context [VStatementCond ?g ?a ?b] =>
    destruct a as [a|]; try discriminate; destruct a; try discriminate;
    destruct b; try discriminate end.
  all: destruct vlv; try discriminate.
  cbn [is_check guarded_stmt]. intros C G u out U H.
  apply andb_true_iff in C as [C B]. apply andb_true_iff in C as [K A].
  apply Nat.leb_le in K.
  cbn [trsVStatementItem lvposfind] in H. unfold declfind, ctxEval, ctxfind in H. cbn [hpos] in H.
  destruct (haccessO d n) eqn:E; cbn [liftToSF ctxEval ctxfind hfind hmove haccessO trsVAssignV trsVAssignVPos hsingle sfbits] in H.
  all: rewrite (eval_low _ _ U A) in H.
  all: match type of H with context [ev HMapEmpty ?g] =>
    destruct (ev HMapEmpty g) as [x|] eqn:X; [|discriminate] end.
  2: discriminate.
  rewrite (eval_low _ _ U B) in H.
  match type of H with context [ev HMapEmpty ?e] =>
    destruct (ev HMapEmpty e) as [y|] eqn:Y; [|discriminate] end.
  inversion H; subst. constructor; [|constructor].
  split; [exact K|]. cbn [snd]. unfold phupdsI. destruct (szIsZero (hbits x)) eqn:Z.
  - exact I.
  - destruct y; try exact I.
    intro Want. specialize (G Want _ _ X Y Z). exact G.
Qed.
End Frame.

(* Both static checks run on the generated AST. They establish that the
   body reads no monitor outputs, even ones written earlier in this block. *)
Definition first_slot := N.to_nat 1078%N.
Local Definition defaults :=
  match monitor_446 with
  | VStatementSeqBlock stmts => firstn 71 stmts
  | _ => []
  end.

Lemma initializers : forallb (is_default first_slot) defaults = true.
Proof. vm_compute. reflexivity. Qed.

Lemma conditions : forallb (is_check first_slot) assertion_body = true.
Proof. vm_compute. reflexivity. Qed.

Local Opaque observer_decls CheckerWithAction_Verification.generated_decls.
Lemma slot_order : map condition_slot assertion_body = seq first_slot 71.
Proof. vm_compute. reflexivity. Qed.

Definition guarded_selection (s : Sample) (wanted : nat -> Prop) :=
  forall i, (i < 71)%nat -> wanted (first_slot + i)%nat -> HumaGuarded s i.

Lemma selected_monitor_is_good (s : Sample) wanted :
  guarded_selection s wanted ->
  good_stmt wanted first_slot observer_decls (fst (sample_state s)) monitor_446.
Proof.
  intros G. change (good_stmt wanted first_slot observer_decls (fst (sample_state s))
    (VStatementSeqBlock (defaults ++ [VStatementSeqBlock assertion_body]))).
  apply good_block, Forall_app. split.
  - apply Forall_forall. intros a Ha. apply good_default.
    exact (proj1 (forallb_forall _ _) initializers a Ha).
  - constructor; [|constructor]. apply good_block, Forall_forall.
    intros a Ha. apply good_check.
    + exact (proj1 (forallb_forall _ _) conditions a Ha).
    + apply In_nth_error in Ha as [i E].
      assert (L : (i < length assertion_body)%nat) by (apply nth_error_Some; congruence).
      intro W. specialize (G i L).
      assert (P : nth_error (map condition_slot assertion_body) i = Some (condition_slot a)).
      { rewrite nth_error_map, E. reflexivity. }
      rewrite slot_order, nth_error_seq, (proj2 (Nat.ltb_lt i 71) L) in P.
      injection P as P. rewrite <- P in W. specialize (G W).
      unfold HumaGuarded in G. rewrite E in G. exact G.
Qed.

Lemma observation_valid (s : Sample) :
  HumaAllGuarded s ->
  forall u p v b k,
    observe_446 (fst (sample_state s)) = Sret ((u,p),v) ->
    sfind k u = Sret (HMapBits b) -> zof b = 1.
Proof.
  intros G u p v b k E F.
  exact (read_one (fun _ => True) first_slot u k b
    (selected_monitor_is_good s _ (fun i L _ => G i L) HMapEmpty ((u,p),v) I E) F I).
Qed.

Local Opaque observe_446.

Definition defined_at (s : Sample) (k : nat) :=
  exists u p v b,
    observe_446 (fst (sample_state s)) = Sret ((u,p),v) /\
    sfind k u = Sret (HMapBits b) /\ szof b = 1 /\ snof b = false /\ 0 <= zof b < 2.

Definition passed_at (s : Sample) (k : nat) :=
  exists u p v b,
    observe_446 (fst (sample_state s)) = Sret ((u,p),v) /\
    sfind k u = Sret (HMapBits b) /\ szof b = 1 /\ zof b = 1.

Lemma slot_passed (s : Sample) (k : nat) :
  HumaAllGuarded s -> defined_at s k -> passed_at s k.
Proof.
  intros G (u & p & v & b & E & F & W & _).
  exists u, p, v, b. exact (conj E (conj F (conj W (observation_valid s G u p v b k E F)))).
Qed.

(* The well-definedness condition is supplied by generated_sample.  It
   contains widths and ranges but does not assert that any test succeeds. *)
Theorem checker_bridge (s : Sample) :
  generated_monitors_defined s -> HumaAllGuarded s -> generated_asserts s.
Proof.
  unfold generated_monitors_defined, generated_asserts.
  intros H G.
  repeat match goal with
  | H : _ /\ _ |- _ /\ _ =>
      let A := fresh in destruct H as [A H]; split;
      [ match type of A with
        | context [sfind ?k _] => exact (slot_passed s k G A)
        end | ]
  end.
  split; [exact (slot_passed s (N.to_nat 1148%N) G H)|exact I].
Qed.
Print Assumptions checker_bridge.

Theorem sample_checker_bridge children inputs registers s :
  generated_sample children inputs registers s ->
  HumaAllGuarded s -> generated_asserts s.
Proof.
  intros (_ & _ & H & _). exact (checker_bridge s H).
Qed.
