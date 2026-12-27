From Coq Require Import List ZArith Bool PeanoNat Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaWireFrame HumaRefShape.
Import ListNotations.
#[local] Existing Instance HumaWireFrame.native_vids.
#[local] Existing Instance HumaWireFrame.native_vidops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Opaque bound ports_n count_n RV.generated_decls RV.settled_signals.

Lemma consecutive_spec ids a z :
  consecutive a z ids = true -> (a <= z)%nat /\ ids = seq a (z-a).
Proof.
  revert a. induction ids as [|x xs IH]; intros a C.
  - apply Nat.eqb_eq in C. subst. rewrite Nat.sub_diag. split; [lia|reflexivity].
  - apply andb_true_iff in C as [L R]. apply Nat.eqb_eq in L. subst.
    destruct (IH _ R) as [A E]. split; [lia|]. rewrite E.
    replace (z-a) with (S (z-S a)) by lia. reflexivity.
Qed.

Definition declarations (d : State) :=
  match d with HMapStr xs => map fst xs | _ => [] end.

Lemma domain_of_ports (top_ports : @VAnsiPortDecls nat) :
  consecutive 0 ports_n (declarations (port_table top_ports)) = true -> exists p,
  declsVAnsiPortDecls top_ports HMapEmpty = Sret p /\
  HMapStrEmpty p /\ declarations p = seq 0 ports_n.
Proof.
  intro H. pose proof (proj2 (consecutive_spec _ _ _ H)) as P.
  rewrite Nat.sub_0_r in P.
  unfold declarations, port_table in P.
  assert (Z : seq 0 ports_n <> []) by (intro X; apply (f_equal (@length nat)) in X; rewrite length_seq in X; discriminate).
  destruct (declsVAnsiPortDecls _ _) as [p|] eqn:E; [|contradiction Z; symmetry;exact P].
  exists p. split; [reflexivity|]. destruct p; try (contradiction Z; symmetry;exact P).
  split; [exact I|exact P].
Qed.

Lemma declare_one d k :
  HMapStrEmpty d -> ~ In k (declarations d) ->
  HMapStrEmpty (hupds d (HMapStr [(k,HMapEmpty)])) /\
  declarations (hupds d (HMapStr [(k,HMapEmpty)])) = declarations d ++ [k].
Proof.
  intros F N. destruct d as [| | |xs]; try contradiction; [split; reflexivity|].
  split; [exact I|].
  cbn [declarations] in *. unfold hupds at 1. fold (@hupds HumaWireFrame.native_vids HumaWireFrame.native_vidops).
  cbn [declarations]. unfold hbinUStr. rewrite map_app.
  assert (A : forall vs, map fst (hbinUStr1 hupds vs [(k,HMapEmpty)]) = map fst vs).
  { induction vs as [|[x v] vs IH]; [reflexivity|]. cbn [hbinUStr1 map fst]. now rewrite IH. }
  rewrite A. unfold hbinUStr2. cbn [filter fst].
  destruct (existsb _ _) eqn:B; [|reflexivity].
  apply existsb_exists in B as [[j v] [M E]]. apply vid_eqb_eq in E. cbn in E. subst j.
  elim N. apply in_map_iff. exists (k,v). auto.
Qed.

Lemma declare_var d i : var_index i <> bound ->
  declsVModuleItem i d = Sret (hupds d (HMapStr [(var_index i,HMapEmpty)])) /\
  bare_decl i = true.
Proof.
  unfold var_index. repeat match goal with
   | |- context [match ?x with _ => _ end] => destruct x; try contradiction end.
  intros _. split; reflexivity.
Qed.

Inductive collected : State -> list (@VModuleItem nat) -> State -> Prop :=
| Cnil d : collected d [] d
| Ccons d i xs a b : declsVModuleItem i d = Sret a -> collected a xs b ->
                      collected d (i::xs) b.

Lemma collected_native d b items :
  collected d (items_list items) b -> declsVModuleItems items d = Sret b.
Proof.
  revert d. induction items; intros d H; inversion H; subst; cbn [declsVModuleItems].
  - match goal with Q : collected _ [] _ |- _ => inversion Q; subst; assumption end.
  - match goal with E : declsVModuleItem _ _ = _ |- _ => rewrite E end. now apply IHitems.
Qed.

Lemma collect_assigns xs d :
  Forall (fun i => exists k e, assignment i = Some (k,e)) xs -> collected d xs d.
Proof.
  induction 1 as [|i xs [k [e E]] _ IH]; [constructor|].
  apply assignment_exact in E. subst i. eapply Ccons; [|exact IH].
  change (Sret (hupds d HMapEmpty) = (Sret d : trsOk State)). now rewrite hupds_empty.
Qed.

Lemma collect_vars xs tail d j :
  consecutive j bound (map var_index xs) = true ->
  HMapStrEmpty d -> declarations d = seq 0 j ->
  Forall (fun i => exists k e, assignment i = Some (k,e)) tail ->
  exists b, collected d (xs ++ tail) b /\ declarations b = seq 0 bound.
Proof.
  revert d j. induction xs as [|i xs IH]; intros d j C F D T.
  - apply Nat.eqb_eq in C. subst. exists d. split; [now apply collect_assigns|exact D].
  - apply andb_true_iff in C as [A B]. apply Nat.eqb_eq in A.
    pose proof (proj1 (consecutive_spec _ _ _ B)) as L.
    pose proof (proj1 (declare_var d i ltac:(lia))) as E.
    assert (N : ~ In (var_index i) (declarations d)) by (rewrite D, in_seq; lia).
    destruct (declare_one _ _ F N) as [F' D'].
    assert (DS : declarations (hupds d (HMapStr [(var_index i,HMapEmpty)])) = seq 0 (S j)).
    { refine (eq_trans D' _). rewrite D, seq_S. now subst. }
    destruct (IH _ _ B F' DS T) as [b [G K]].
    exists b. split; [eapply Ccons; eassumption|exact K].
Qed.

Lemma table_spec (m : @VModuleDecl nat) (d : State) (g : @VModuleDecl nat -> State)
    xs ys p items :
  g = declsVModuleDecl -> d = g m ->
  (match m with VModuleDeclAnsi _ VParamPortsNil ps its => ps = p /\ its = items
   | _ => False end) ->
  items_list items = xs ++ ys ->
  consecutive 0 ports_n (declarations (port_table p)) = true ->
  consecutive ports_n bound (map var_index xs) = true ->
  Forall (fun i => exists k e, assignment i = Some (k,e)) ys ->
  declarations d = seq 0 bound.
Proof.
  intros G D. destruct m as [nm params ps ys']. destruct params; try contradiction.
  intros [-> ->] E P L T. subst d g.
  destruct (domain_of_ports p P) as [a [A [F D]]].
  destruct (collect_vars _ _ _ _ L F D T) as [b [U Y]].
  rewrite <- E in U. apply collected_native in U.
  unfold declsVModuleDecl. cbn [declsVParamPorts]. rewrite A,U. exact Y.
Qed.

Lemma body_layout : items_list RC.generated_items = vars ++ assigns.
Proof. exact (eq_sym (firstn_skipn count_n body)). Qed.
Lemma ref_bare : forallb bare_decl vars = true.
Proof.
  apply forallb_forall. intros i I.
  refine (proj2 (declare_var HMapEmpty _ _)).
  pose proof (in_map var_index _ _ I) as M.
  rewrite (proj2 (consecutive_spec _ _ _ declaration_structure)) in M.
  apply in_seq in M. lia.
Qed.

Local Transparent RV.generated_decls.
Lemma port_cover : consecutive 0 ports_n (declarations (port_table top_ports)) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma reference_table : RV.generated_decls = (@declsVModuleDecl SZ_sz_ops RV.native_vids RV.native_vidops) RC.generated_module.
Proof. reflexivity. Qed.
Lemma ref_domain :
  Forall (fun i => exists k e, assignment i = Some (k,e)) assigns ->
  declarations RV.generated_decls = seq 0 bound.
Proof.
  intro D.
  refine (table_spec RC.generated_module RV.generated_decls
    (@declsVModuleDecl SZ_sz_ops RV.native_vids RV.native_vidops)
    vars assigns top_ports RC.generated_items eq_refl reference_table _
    body_layout port_cover declaration_structure D).
  split; reflexivity.
Qed.
