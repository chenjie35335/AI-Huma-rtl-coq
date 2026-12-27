From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaGuard HumaWireFrame HumaWires HumaWireEval HumaSweep HumaSettled HumaPorts HumaAllWires.
Import ListNotations.
#[local] Existing Instance HumaWireFrame.native_vids.
#[local] Existing Instance HumaWireFrame.native_vidops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Opaque generated_decls observer_decls checker_bound internal_start.
Definition single_pair (p : @VNamedPortConn nat) :=
  match p with VNamedPortConnE j (VExprId k) => [(j,k)] | _ => [] end.
Fixpoint bindings (ps : @VNamedPortConns nat) :=
  match ps with
  | VNamedPortConnsOne p => single_pair p
  | VNamedPortConnsCons p ps => single_pair p ++ bindings ps
  end.

Lemma filter_key (P : nat -> bool) vs k :
  P k = true -> haccessV (filter (fun z => P (fst z)) vs) k = haccessV vs k.
Proof.
  intro E. induction vs as [|[j v] vs IH]; [reflexivity|].
  cbn [filter fst haccessV].
  destruct (@vid_eqb HumaWireFrame.native_vids HumaWireFrame.native_vidops k j) eqn:D.
  - apply vid_eqb_eq in D. subst j. rewrite E. cbn [haccessV]. now rewrite vid_eqb_refl.
  - destruct (P j); [cbn [haccessV]; rewrite D|]; exact IH.
Qed.
Lemma filtered_key os o j :
  In j os -> haccessO (hfilter os o) j = haccessO o j.
Proof.
  intro J. destruct o; try reflexivity.
  apply (filter_key (fun x => if existsb (fun f => @vid_eqb HumaWireFrame.native_vids HumaWireFrame.native_vidops x f) os then true else false)). assert (existsb (fun f => @vid_eqb HumaWireFrame.native_vids HumaWireFrame.native_vidops j f) os = true) as A.
  { apply existsb_exists. exists j. now rewrite vid_eqb_refl. }
  now rewrite A.
Qed.
Lemma keep_key k a b :
  HMapStrEmpty a -> HMapStrEmpty b -> haccessO b k = None ->
  haccessO (hupds a b) k = haccessO a k.
Proof.
  intros A B E. destruct a, b; try contradiction; try reflexivity; try exact E.
  cbn [hupds haccessO] in *. rewrite <- haccessV_hbinUStr_no_effect; [reflexivity|].
  rewrite <- haccessV_In. congruence.
Qed.
Lemma add_key k a b :
  HMapStrEmpty a -> HMapStrEmpty b -> haccessO a k = None ->
  haccessO (hupds a b) k = haccessO b k.
Proof.
  intros A B E. destruct a as [| | |xs], b as [| | |ys]; try contradiction; try reflexivity; try exact E.
  cbn [hupds haccessO] in *. unfold hbinUStr. rewrite haccessV_app.
  assert (N : ~In k (map fst xs)) by (rewrite <- haccessV_In; congruence).
  assert (Y : haccessV (hbinUStr1 hupds xs ys) k = None).
  { clear N. induction xs as [|[x v] xs IH]; [reflexivity|].
    cbn [hbinUStr1 haccessV] in *. destruct (@vid_eqb HumaWireFrame.native_vids HumaWireFrame.native_vidops k x); [discriminate|auto]. }
  rewrite Y. apply (filter_key (fun x => negb (existsb (fun z => @vid_eqb HumaWireFrame.native_vids HumaWireFrame.native_vidops (fst z) x) xs))). apply negb_true_iff.
  destruct (existsb _ _) eqn:D; [|reflexivity].
  apply existsb_exists in D as [[j v] [M Q]]. apply vid_eqb_eq in Q. cbn in Q. subst j.
  elim N. apply in_map_iff. exists (k,v). auto.
Qed.
Lemma distinct_destinations : NoDup (map snd (bindings connections_1077)).
Proof. apply unique_sound. vm_compute. reflexivity. Qed.

Section Outputs.
Definition d : @State HumaWireFrame.native_vids := generated_decls.
Local Transparent d.
Variables (s : State) (os : list nat) (o : State).
Definition image (pairs : list (nat * nat)) (u : State) :=
  HMapStrEmpty u /\
  (forall k, ~In k (map snd pairs) -> haccessO u k = None) /\
  (forall j k v, In (j,k) pairs -> In j os -> haccessO o j = Some v -> haccessO u k = Some v).
Lemma joined_image ps qs a b :
  NoDup (map snd (ps ++ qs)) -> image ps a -> image qs b ->
  image (ps ++ qs) (hupds a b).
Proof.
  intros D [A [N P]] [B [M Q]]. rewrite map_app in D. split.
  - destruct a,b; try contradiction; exact I.
  - split.
    + intros k L. rewrite map_app, in_app_iff in L. rewrite keep_key by auto. auto.
    + intros j k v H I V. apply in_app_iff in H.
      assert (R : In k (map snd ps) -> In k (map snd qs) -> False).
      { intros X Y. clear -D X Y. revert D X. induction (map snd ps) as [|x xs IH]; [contradiction|].
        intros D [E|X]; inversion D; subst; [apply H1; apply in_or_app; now right|auto]. }
      destruct H as [H|H].
      * assert (K : In k (map snd ps)) by exact (in_map snd _ _ H).
        rewrite keep_key by auto. exact (P _ _ _ H I V).
      * assert (K : In k (map snd qs)) by exact (in_map snd _ _ H).
        rewrite add_key by auto. exact (Q _ _ _ H I V).
Qed.

Lemma port_image p :
  safe_port internal_start p = true ->
  exists u, trsVModuleInsMTrsOutput d fmapEmpty HMapEmpty [] s os p o = Sret u /\
    image (single_pair p) u.
Proof.
  destruct p as [|j e|]; try discriminate. destruct e; try discriminate.
  intro K. apply Nat.ltb_lt in K.
  assert (L : internal_start <= checker_bound) by (apply Nat.leb_le; vm_compute; reflexivity).
  pose proof (checker_declared d n (or_introl eq_refl) (Nat.lt_le_trans _ _ _ K L)) as D.
  cbn [single_pair trsVModuleInsMTrsOutput lvposfind]. unfold declfind, ctxfind. cbn [hpos].
  destruct (find (@vid_eqb HumaWireFrame.native_vids HumaWireFrame.native_vidops j) os) as [z|] eqn:Z.
  - destruct (haccessO d n) eqn:Q; [|exact (False_rect _ (D Q))].
    cbn [liftToSF hfind hmove haccessO].
    destruct (haccessO o j) eqn:Y.
    + eexists. split; [reflexivity|]. split; [exact I|]. split.
      * intros k N. cbn [trsVAssignV trsVAssignVPos hsingle haccessO haccessV].
        match goal with |- context [if ?b then _ else _] => destruct b eqn:E end; [|reflexivity].
        apply vid_eqb_eq in E. subst. elim N. now left.
      * intros x k v [E|[]] J V. injection E as <- <-. rewrite Y in V. injection V as <-.
        cbn [trsVAssignV trsVAssignVPos hsingle haccessO haccessV]. now rewrite vid_eqb_refl.
    + eexists. split; [reflexivity|]. split; [exact I|]. split; [reflexivity|].
      intros x k v [E|[]] J V. injection E as <- <-. congruence.
  - eexists. split; [reflexivity|]. split; [exact I|]. split; [reflexivity|].
    intros x k v [E|[]] J V. injection E as <- <-.
    pose proof (find_none _ _ Z _ J) as V0. rewrite vid_eqb_refl in V0. discriminate.
Qed.

Lemma ports_image ps :
  safe_ports internal_start ps = true -> NoDup (map snd (bindings ps)) ->
  exists u, trsVModuleInsMTrsOutputs d fmapEmpty HMapEmpty [] s os ps o = Sret u /\
    image (bindings ps) u.
Proof.
  induction ps as [p|p ps IH]; intros C N; [exact (port_image _ C)|].
  apply andb_true_iff in C as [F G].
  destruct (port_image p F) as [a [A P]].
  assert (D : NoDup (map snd (bindings ps))).
  { cbn [bindings] in N. rewrite map_app in N. clear -N.
    revert N. induction (map snd (single_pair p)); [auto|]. intros N. inversion N. auto. }
  destruct (IH G D) as [b [B Q]].
  exists (hupds a b). split; [cbn [trsVModuleInsMTrsOutputs]; now rewrite A,B|].
  exact (joined_image _ _ _ _ N P Q).
Qed.
End Outputs.
