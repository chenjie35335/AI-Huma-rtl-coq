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
Local Opaque generated_decls observer_decls checker_bound.

Definition internal_start := N.to_nat 914%N.
Fixpoint ordered (j : nat) (xs : list (@VModuleItem nat)) :=
  match xs with
  | [] => true
  | i::rest => match assignment i with
    | Some (k,e) => Nat.eqb j k && Nat.ltb k checker_bound && supported e && ordered (S j) rest
    | None => false
    end
  end.

Lemma shape_unique xs :
  state_keys_unique xs = true -> KeysUnique (map fst xs).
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
  settled_defined st = true ->
  hfind [HEltVid k] st = Some v -> hmergeR st (HMapStr [(k,v)]) = st.
Proof.
  intros S E. destruct st as [| | |fs]; try discriminate.
  apply andb_true_iff in S as [S _]. apply hmergeR_absorbed.
  - exact (shape_unique _ S).
  - intros j [H|[]]. cbn [fst] in H. subst j.
    rewrite E. cbn [hfind hmove haccessO haccessV]. now rewrite vid_eqb_refl.
Qed.

Lemma shape_flat st : settled_defined st = true -> HMapStrEmpty st.
Proof. intros S. apply andb_true_iff in S as [S _]. destruct st; try discriminate; exact I. Qed.

Section Fixed.
Variable ms : MTrss.
Local Notation run := (sweep generated_decls ms).
Local Notation tick := (step generated_decls ms).

Lemma suffix_frame xs s k :
  forallb (is_tail internal_start) xs = true ->
  (internal_start <= k)%nat -> HMapStrEmpty (fst s) ->
  hfind [HEltVid k] (fst (run xs s)) = hfind [HEltVid k] (fst s).
Proof.
  revert s. induction xs as [|i rest IH]; [reflexivity|].
  intros s H K F. apply andb_true_iff in H as [A B].
  destruct (tail_step generated_decls ms s internal_start i A) as [u [L E]].
  destruct (below_frame internal_start u (fst s) k F L K) as [Y Z].
  change (hfind [HEltVid k] (fst (run rest (tick i s))) = hfind [HEltVid k] (fst s)).
  rewrite IH by (try assumption; exact (eq_ind_r HMapStrEmpty Y E)). exact (eq_trans (f_equal (hfind [HEltVid k]) E) Z).
Qed.

Lemma sweep_cons x xs s : run (x :: xs) s = run xs (tick x s).
Proof. reflexivity. Qed.

Lemma ordered_frame xs tail j s k :
  ordered j xs = true -> forallb (is_tail internal_start) tail = true ->
  (internal_start <= k < j)%nat -> HMapStrEmpty (fst s) ->
  hfind [HEltVid k] (fst (run (xs++tail) s)) = hfind [HEltVid k] (fst s).
Proof.
  revert j s. induction xs as [|i xs IH]; intros j s O T [A B] F.
  - now apply suffix_frame.
  - cbn [ordered] in O. destruct (assignment i) as [[x e]|] eqn:E; [|discriminate].
    apply assignment_exact in E. subst i.
    apply andb_true_iff in O as [C R]. apply andb_true_iff in C as [C _].
    apply andb_true_iff in C as [C _]. apply Nat.eqb_eq in C. subst x.
    rewrite <- app_comm_cons, sweep_cons.
    rewrite drive_step. match goal with |- context [match ?q with Some _ => _ | None => _ end] => destruct q end.
    2: exact (IH (S j) _ R T (conj A (Nat.lt_lt_succ_r _ _ B)) F).
    match goal with |- context [match ?q with Sret _ => _ | Fail _ => _ end] => destruct q end.
    2: exact (IH (S j) _ R T (conj A (Nat.lt_lt_succ_r _ _ B)) F).
    rewrite (IH (S j) _ R T (conj A (Nat.lt_lt_succ_r _ _ B))) by (apply hmergeR_HMapStrEmpty; [exact F|exact I]).
    cbn [fst]. rewrite hmergeR_hfind by (try assumption;exact I).
    cbn [hfind hmove haccessO haccessV]. destruct (@vid_eqb HumaWireFrame.native_vids HumaWireFrame.native_vidops k j) eqn:D; [|reflexivity].
    apply vid_eqb_eq in D. subst. elim (Nat.lt_irrefl _ B).
Qed.

Definition settled_assignment (state : State) (i : @VModuleItem nat) :=
  match assignment i with
  | Some (k,e) => wfind observer_decls [] state HMapEmpty k =
                  evalExpr observer_decls fmapEmpty [] state HMapEmpty e
  | None => False
  end.

Lemma ordered_fixed xs tail j s p :
  ordered j xs = true -> forallb (is_tail internal_start) tail = true ->
  (internal_start <= j)%nat -> settled_defined s = true ->
  fst (run (xs++tail) (s,p)) = s ->
  Forall (settled_assignment s) xs.
Proof.
  revert j. induction xs as [|i xs IH]; intros j O T J S Fix; [constructor|].
  cbn [ordered] in O. destruct (assignment i) as [[x e]|] eqn:E; [|discriminate].
  apply assignment_exact in E. subst i.
  apply andb_true_iff in O as [C R]. apply andb_true_iff in C as [C H].
  apply andb_true_iff in C as [C L]. apply Nat.eqb_eq in C. subst x.
  apply Nat.ltb_lt in L.
  destruct (checker_eval s e S H) as [v [Eval Obs]].
  pose proof (checker_declared _ j (or_introl eq_refl) L) as D.
  rewrite <- app_comm_cons, sweep_cons, drive_step in Fix. cbn [fst snd] in Fix.
  match type of Fix with context [match ?q with Some _ => _ | None => _ end] =>
    destruct q eqn:Q end; [|exact (False_rect _ (D Q))].
  match type of Fix with context [match ?q with Sret _ => _ | Fail _ => _ end] =>
    assert (Read : q = Sret v) by exact Eval; rewrite Read in Fix end.
  pose proof (shape_flat s S) as F.
  assert (Y : hfind [HEltVid j] s = Some v).
  { pose proof (ordered_frame xs tail (Datatypes.S j) (hmergeR s (HMapStr [(j,v)]),p)
       j R T (conj J (Nat.lt_succ_diag_r _)) (hmergeR_HMapStrEmpty s (HMapStr [(j,v)]) F I)) as P.
    refine (eq_trans (f_equal (hfind [HEltVid j]) (eq_sym Fix)) (eq_trans P _)). cbn [fst]. rewrite hmergeR_hfind by (try assumption;exact I).
    cbn [hfind hmove haccessO haccessV]. now rewrite vid_eqb_refl. }
  constructor.
  - cbn [settled_assignment assignment drive].
    rewrite checker_read by (try exact L; right; reflexivity).
    transitivity (Sret v : trsOk State); [|exact (eq_sym Obs)].
    unfold sfind. match goal with |- context [match ?q with Some _ => _ | None => _ end] =>
      assert (A: q = Some v) by exact Y; now rewrite A end.
  - apply (IH _ R T (Nat.le_trans _ _ _ J (Nat.le_succ_diag_r _)) S).
    exact (eq_trans (f_equal (fun s0 => fst (run (xs++tail) (s0,p)))
      (eq_sym (same_update _ _ _ S Y))) Fix).
Qed.
End Fixed.
