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

Lemma add_field (s : State) k v j :
  HMapStrEmpty s ->
  HMapStrEmpty (hadd [HEltVid k] v s) /\
  haccessO (hadd [HEltVid k] v s) j =
    if @vid_eqb HumaWireFrame.native_vids HumaWireFrame.native_vidops j k
    then Some v else haccessO s j.
Proof.
  destruct s as [| | |xs]; intro S; try contradiction; split; try exact I; try reflexivity.
  cbn [hadd hsingle haccessO].
  clear S. induction xs as [|[x a] xs IH]; [reflexivity|].
  cbn [hiterStr fst snd haccessV].
  destruct (@vid_eqb HumaWireFrame.native_vids HumaWireFrame.native_vidops k x) eqn:T.
  - apply vid_eqb_eq in T. subst x. cbn [haccessV]. destruct (vid_eqb j k); reflexivity.
  - cbn [haccessV]. rewrite IH. destruct (vid_eqb j x) eqn:Y; [|reflexivity].
    apply vid_eqb_eq in Y. subst x. destruct (vid_eqb j k) eqn:Z; [|reflexivity].
    apply vid_eqb_eq in Z. subst j. now rewrite vid_eqb_refl in T.
Qed.

Section Inputs.
Variables (st : State) (iv : list nat).
Local Notation one := (trsVModuleInsMTrsInput d fmapEmpty [] st iv).
Local Notation many := (trsVModuleInsMTrsInputs d fmapEmpty [] st iv).
Definition transferred (pairs : list (nat*nat)) a b :=
  HMapStrEmpty b /\
  (forall j, ~In j (map fst pairs) -> haccessO b j = haccessO a j) /\
  (forall j k v, In (j,k) pairs -> In j iv ->
     wfind d [] st HMapEmpty k = Sret v -> haccessO b j = Some v).

Lemma one_transfer p a b :
  safe_port internal_start p = true -> HMapStrEmpty a ->
  one p a = Sret b -> transferred (single_pair p) a b.
Proof.
  destruct p as [|i e|]; try discriminate. destruct e; try discriminate.
  intros _ F. cbn [trsVModuleInsMTrsInput single_pair evalExpr].
  destruct (find (@vid_eqb HumaWireFrame.native_vids HumaWireFrame.native_vidops i) iv) as [y|] eqn:Y.
  - destruct (wfind d [] st HMapEmpty n) as [v|] eqn:V; intros [= <-].
    + split; [exact (proj1 (add_field _ i v i F))|]. split.
      * intros j N. change (haccessO (hadd [HEltVid i] v a) j = haccessO a j). rewrite (proj2 (add_field _ _ _ _ F)).
        destruct (@vid_eqb HumaWireFrame.native_vids HumaWireFrame.native_vidops j i) eqn:E; [|reflexivity].
        apply vid_eqb_eq in E. subst. elim N. now left.
      * intros j k u [E|[]] I T. injection E as <- <-. rewrite V in T. injection T as <-.
        change (haccessO (hadd [HEltVid i] v a) i = Some v). rewrite (proj2 (add_field _ _ _ _ F)), vid_eqb_refl. reflexivity.
    + split; [exact F|]. split; [reflexivity|].
      intros j k u [E|[]] I T. injection E as <- <-. congruence.
  - intros [= <-]. split; [exact F|]. split; [reflexivity|].
    intros j k u [E|[]] I T. injection E as <- <-.
    pose proof (find_none _ _ Y _ I) as Z. now rewrite vid_eqb_refl in Z.
Qed.

Lemma many_transfer ps a b :
  safe_ports internal_start ps = true -> NoDup (map fst (bindings ps)) ->
  HMapStrEmpty a -> many ps a = Sret b -> transferred (bindings ps) a b.
Proof.
  revert a. induction ps as [p|p ps IH]; intros a C D F E; [exact (one_transfer _ _ _ C F E)|].
  apply andb_true_iff in C as [A B]. cbn [trsVModuleInsMTrsInputs] in E.
  destruct (one _ _) as [u|] eqn:V; [|discriminate].
  destruct (one_transfer _ _ _ A F V) as [U [N P]].
  cbn [bindings] in D. rewrite map_app in D.
  assert (D0 : NoDup (map fst (bindings ps))).
  { clear -D. revert D. induction (map fst (single_pair p)); [auto|]. intros D. inversion D. auto. }
  destruct (IH _ B D0 U E) as [L [M Q]].
  cbn [bindings]. split; [exact L|]. split.
  - intros j X. rewrite map_app, in_app_iff in X. rewrite M, N by auto. reflexivity.
  - intros j k v H I W. apply in_app_iff in H as [H|H]; [|exact (Q _ _ _ H I W)].
    rewrite M; [exact (P _ _ _ H I W)|].
    pose proof (in_map fst _ _ H) as X. change (In j (map fst (single_pair p))) in X.
    clear -X D. revert D X. induction (map fst (single_pair p)) as [|x xs IH]; [contradiction|].
    intros D [E|X]; inversion D; subst; [intro J; apply H1; apply in_or_app; now right|auto].
Qed.
End Inputs.
Lemma distinct_sources : NoDup (map fst (bindings connections_1077)).
Proof. apply unique_sound. vm_compute. reflexivity. Qed.
