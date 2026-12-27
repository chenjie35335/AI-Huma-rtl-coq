From Coq Require Import List ZArith Bool PeanoNat Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaWireFrame HumaRefShape.
Import ListNotations.
#[local] Existing Instance HumaWireFrame.native_vids.
#[local] Existing Instance HumaWireFrame.native_vidops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Opaque bound ports_n count_n RV.generated_decls RV.settled_signals.

From Huma Require Import HumaRefSupported HumaRefDecl HumaRefEval.
From Huma Require HumaAllWires.
Lemma assigns_split : assigns = internal ++ external.
Proof. symmetry. apply firstn_skipn. Qed.
Local Opaque assigns body vars internal external.

Lemma disjoint_unique (xs ys : list nat) :
  NoDup xs -> NoDup ys -> (forall k, In k xs -> In k ys -> False) -> NoDup (xs++ys).
Proof.
  intros X Y. induction X as [|k xs N X IH]; [exact (fun _ => Y)|].
  intros D. constructor.
  - rewrite in_app_iff. intros [M|M]; [contradiction|exact (D k (or_introl eq_refl) M)].
  - apply IH. intros j M. exact (D j (or_intror M)).
Qed.
Lemma external_low k : In k (map driver_id external) -> k < ports_n.
Proof.
  intros M. destruct (proj1 (in_map_iff driver_id external k) M) as [i [E I]]. subst k.
  exact (proj1 (Nat.ltb_lt _ _) (proj1 (forallb_forall _ _) external_bound i I)).
Qed.
Lemma ref_unique : NoDup (map driver_id assigns).
Proof.
  rewrite assigns_split, map_app, (proj2 (consecutive_spec _ _ _ driver_structure)).
  apply disjoint_unique; [apply seq_NoDup|exact (HumaAllWires.unique_sound _ external_unique)|].
  intros k I J. apply in_seq in I. apply external_low in J. lia.
Qed.
Lemma ref_bounded : Forall (fun i => driver_id i < bound) assigns.
Proof.
  apply Forall_forall. intros i M. apply (in_map driver_id) in M.
  destruct (consecutive_spec _ _ _ driver_structure) as [B T].
  rewrite assigns_split, map_app, T, in_app_iff in M.
  destruct M as [M|M]; [apply in_seq in M|apply external_low in M]; lia.
Qed.
Lemma shape_unique xs :
  RV.state_keys_unique xs = true -> KeysUnique (map fst xs).
Proof.
  induction xs as [|[k v] xs IH].
  - intros _ [|n] m N x y E. all: discriminate.
  - intros C. apply andb_true_iff in C as [A B]. apply negb_true_iff in A.
    cbn [map fst]. apply (@KeysUnique_cons_spec HumaWireFrame.native_vids); [apply IH; assumption|].
    intros I. apply in_map_iff in I as [[j a] [E M]]. cbn in E. subst j.
    assert (X : existsb (fun entry : nat * State => Nat.eqb k (fst entry)) xs = true).
    { apply existsb_exists. exists (k,a). split; [exact M|apply Nat.eqb_refl]. }
    congruence.
Qed.

Lemma same_update st k v :
  RV.settled_defined st = true ->
  hfind [HEltVid k] st = Some v -> hmergeR st (HMapStr [(k,v)]) = st.
Proof.
  intros S E. destruct st as [| | |fs]; try discriminate.
  apply andb_true_iff in S as [S _]. apply hmergeR_absorbed.
  - exact (shape_unique _ S).
  - intros j [H|[]]. cbn [fst] in H. subst j.
    rewrite E. cbn [hfind hmove haccessO haccessV]. now rewrite vid_eqb_refl.
Qed.

Lemma shape_flat st : RV.settled_defined st = true -> HMapStrEmpty st.
Proof. intros S. apply andb_true_iff in S as [S _]. destruct st; try discriminate; exact I. Qed.

Section Fixed.
Variable ms : MTrss.
Local Notation run := (sweep RV.generated_decls ms).
Local Notation tick := (step RV.generated_decls ms).

Lemma sweep_cons x xs s : run (x :: xs) s = run xs (tick x s).
Proof. reflexivity. Qed.

Definition settled_assignment (state : State) (i : @VModuleItem nat) :=
  match assignment i with
  | Some (k,e) => wfind RV.generated_decls [] state HMapEmpty k =
                  evalExpr RV.generated_decls fmapEmpty [] state HMapEmpty e
  | None => False
  end.
Lemma writes_frame xs k s :
  forallb supported_drive xs = true ->
  ~ In k (map driver_id xs) ->
  HMapStrEmpty (fst s) ->
  hfind [HEltVid k] (fst (run (xs) s)) = hfind [HEltVid k] (fst s).
Proof.
  revert s. induction xs as [|i xs IH]; intros s O T F.
  - reflexivity.
  - apply andb_true_iff in O as [C R]. unfold supported_drive in C.
    destruct (assignment i) as [[j e]|] eqn:E; [|discriminate].
    apply assignment_exact in E. subst i.
    cbn [map app driver_id assignment drive] in T.
    assert (N : ~ In k (map driver_id xs)) by (intro B; apply T; right; exact B).
    rewrite sweep_cons.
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
  forallb supported_drive xs = true ->
  NoDup (map driver_id xs) ->
  Forall (fun i => driver_id i < bound) xs ->
  RV.settled_defined s = true ->
  fst (run (xs) (s,p)) = s ->
  Forall (settled_assignment s) xs.
Proof.
  induction xs as [|i xs IH]; intros O T B S Fix; [constructor|].
  apply andb_true_iff in O as [C R]. unfold supported_drive in C.
  destruct (assignment i) as [[j e]|] eqn:E; [|discriminate].
  apply assignment_exact in E. subst i. inversion B as [|? ? L W]; subst. cbn [driver_id assignment drive] in L.
  cbn [map app driver_id assignment drive] in T. inversion T as [|a rest N U]; subst.
  destruct (reference_eval s e S C) as [v Eval].
  pose proof (reference_declared j L) as D.
  rewrite sweep_cons, drive_step in Fix. cbn [fst snd] in Fix.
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
    transitivity (Sret v : trsOk State); [|exact (eq_sym Eval)].
    unfold wfind, declfind. cbn [hpos].
    destruct (haccessO RV.generated_decls j); [|contradiction].
    change (liftToSF (hfind [HEltVid j] s) TrsUndriven = (Sret v : trsOk State)). now rewrite Y.
  - apply (IH R U W S).
    exact (eq_trans (f_equal (fun s0 => fst (run (xs) (s0,p)))
      (eq_sym (same_update _ _ _ S Y))) Fix).
Qed.
End Fixed.
