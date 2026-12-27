From Coq Require Import List ZArith Bool PeanoNat.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaGuard.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Instance native_vids : vid_t_c := {| vid_t := nat |}.
#[local] Instance native_vidops : vid_ops := {| vid_eq_dec := Nat.eq_dec |}.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.

(* A suffix must not change fields belonging to the earlier checker logic.
   This includes the last instance, irrespective of its supplied transition. *)
Section Suffix.
Variable base : nat.
Definition below (u : State) :=
  match u with
  | HMapStr fs => Forall (fun kv => (fst kv < base)%nat) fs
  | HMapEmpty => True
  | _ => False
  end.

Lemma below_merge u v : below u -> below v -> below (hupds u v).
Proof.
  destruct u as [| | |xs], v as [| | |ys]; cbn [below hupds];
    intros U V; try contradiction; auto.
  unfold hbinUStr. apply Forall_app. split.
  - induction U as [|[k x] xs H U IH]; cbn [hbinUStr1]; constructor; auto.
  - apply Forall_forall. intros kv Hkv.
    apply filter_In in Hkv as [Hkv _]. exact (proj1 (Forall_forall _ _) V kv Hkv).
Qed.

Lemma below_frame u s k : HMapStrEmpty s -> below u -> (base <= k)%nat ->
  HMapStrEmpty (hmergeR s u) /\ hfind [HEltVid k] (hmergeR s u) = hfind [HEltVid k] s.
Proof.
  intros F U K. assert (B : HMapStrEmpty u) by (destruct u; cbn in *; auto).
  split; [now apply hmergeR_HMapStrEmpty|]. rewrite hmergeR_hfind by assumption.
  destruct u as [| | |xs]; try contradiction; auto.
  cbn [hfind hmove haccessO]. clear B. induction U as [|[j y] xs H U IH]; auto.
  cbn [haccessV]. destruct (@vid_eqb native_vids native_vidops k j) eqn:E; auto.
  apply vid_eqb_eq in E. subst j. exact (False_rect _ (Nat.lt_irrefl k (Nat.lt_le_trans _ _ _ H K))).
Qed.

Variables d st : State.
Variable ms : MTrss.
Local Notation one_output := (trsVModuleInsMTrsOutput d fmapEmpty HMapEmpty [] st).
Local Notation many_outputs := (trsVModuleInsMTrsOutputs d fmapEmpty HMapEmpty [] st).
Definition safe_port (p : @VNamedPortConn nat) :=
  match p with
  | VNamedPortConnE _ (VExprId k) => Nat.ltb k base
  | _ => false
  end.
Fixpoint safe_ports (ps : @VNamedPortConns nat) :=
  match ps with
  | VNamedPortConnsOne p => safe_port p
  | VNamedPortConnsCons p rest => safe_port p && safe_ports rest
  end.

Lemma safe_output os p o u :
  safe_port p = true -> one_output os p o = Sret u -> below u.
Proof.
  destruct p as [|j e|]; try discriminate. destruct e; try discriminate.
  intros K E. apply Nat.ltb_lt in K.
  cbn [trsVModuleInsMTrsOutput lvposfind] in E.
  unfold declfind, ctxfind in E. cbn [hpos] in E.
  destruct (find _ os); [|inversion E; exact I].
  destruct (haccessO d n); [|discriminate].
  cbn [liftToSF hfind hmove haccessO] in E.
  destruct (haccessO o j); inversion E; [constructor; [exact K|constructor]|exact I].
Qed.

Lemma safe_outputs os ps o u :
  safe_ports ps = true -> many_outputs os ps o = Sret u -> below u.
Proof.
  revert u. induction ps; intros u K E.
  - eapply safe_output; eassumption.
  - apply andb_true_iff in K as [A B]. cbn [trsVModuleInsMTrsOutputs] in E.
    destruct (one_output _ _ _) eqn:F; [|discriminate].
    destruct (many_outputs _ _ _) eqn:G; [|discriminate].
    inversion E; subst. eapply below_merge; [eapply safe_output; eassumption|].
    eapply IHps; eauto.
Qed.
Local Notation stmt := (trsVStatementItem d fmapEmpty HMapEmpty [] st false).
Definition is_empty_cond (p : @VStatementItem nat) :=
  match p with
  | VStatementCond _ (Some (VStatementSeqBlock [])) None => true
  | _ => false
  end.

Lemma empty_block ss :
  forallb is_empty_cond ss = true ->
  forall out, stmt (VStatementSeqBlock ss) HMapEmpty = Sret out ->
  out = (HMapEmpty,HMapEmpty,HMapEmpty).
Proof.
  induction ss as [|s ss IH]; intros K out E; [now inversion E|].
  apply andb_true_iff in K as [A B].
  assert (Q : exists g, s = VStatementCond g (Some (VStatementSeqBlock [])) None).
  { destruct s; try discriminate. destruct ts as [p|]; try discriminate.
    destruct p; try discriminate. match goal with |- context [VStatementSeqBlock ?l] => destruct l end; try discriminate. destruct fs; try discriminate. eauto. }
  destruct Q as [g ->]. cbn [trsVStatementItem iterate_update] in E.
  destruct (evalExpr _ _ _ _ _ _) eqn:G; [|discriminate].
  cbn [sfbits pnfupds fst phupds hupds] in E.
  cbn [trsVStatementItem] in IH.
  match type of IH with context [@iterate_update _ _ _ _ ?f ?a ?b ?c ?e ss HMapEmpty] =>
    destruct (iterate_update f a b c e ss HMapEmpty) eqn:T end.
  - specialize (IH B _ eq_refl). subst. now inversion E.
  - discriminate.
Qed.
End Suffix.

Definition step (d : State) (ms : MTrss) (i : @VModuleItem nat) (s : IFF) :=
  match trsVModuleItem d fmapEmpty HMapEmpty ms i s with
  | Sret s' => s'
  | Fail _ => s
  end.
Fixpoint items_list (xs : @VModuleItems nat) : list (@VModuleItem nat) :=
  match xs with
  | VModuleItemsOne i => [i]
  | VModuleItemsCons i tail => i :: items_list tail
  end.
Definition sweep d ms xs := fold_left (fun s i => step d ms i s) xs.

Lemma run_sweep d ms xs s out :
  trsVModuleItems d fmapEmpty HMapEmpty ms xs s = Sret out ->
  sweep d ms (items_list xs) s = out.
Proof.
  revert s. induction xs; intros s E; cbn [trsVModuleItems] in E.
  - unfold sweep, step. cbn [items_list fold_left]. now rewrite E.
  - apply IHxs. unfold step. destruct (trsVModuleItem _ _ _ _ i s); exact E.
Qed.

Definition drive k e : @VModuleItem nat :=
  VModuleItemNonPort (VNonPortModuleOrGenerateItem (VModuleOrGenerateItemCommon
    (VModuleCommonItemContAssign (VContAssignNet (VAssignsOne (VAssignO (VExprId k) e)))))).
Definition assignment (i : @VModuleItem nat) :=
  match i with
  | VModuleItemNonPort (VNonPortModuleOrGenerateItem (VModuleOrGenerateItemCommon
      (VModuleCommonItemContAssign (VContAssignNet (VAssignsOne (VAssignO (VExprId k) e)))))) =>
      Some (k,e)
  | _ => None
  end.

Lemma assignment_exact i k e : assignment i = Some (k,e) -> i = drive k e.
Proof.
  unfold assignment. repeat match goal with
    | |- context [match ?x with _ => _ end] => destruct x; try discriminate
    end. now intros [= -> ->].
Qed.

Definition is_tail base (i : @VModuleItem nat) :=
  match i with
  | VModuleItemNonPort (VNonPortModuleOrGenerateItem (VModuleOrGenerateItemIns
     (VModuleInsOne _ _ (VHierInsOne _ (VPortConnsNamed ps))))) => safe_ports base ps
  | VModuleItemNonPort (VNonPortModuleOrGenerateItem (VModuleOrGenerateItemCommon
     (VModuleCommonItemAlways VAlwaysFF (VStatementO (VStatementProcTimingControl _
       (VStatementSeqBlock ss)))))) => forallb is_empty_cond ss
  | _ => match assignment i with Some (k,_) => Nat.ltb k base | _ => false end
  end.

Section Steps.
Variables (d : State) (ms : MTrss) (s : IFF).
Local Notation calc := (trsVModuleOrGenerateItem d fmapEmpty HMapEmpty [] (fst s) ms).

Lemma drive_step k e :
  step d ms (drive k e) s =
  match haccessO d k, evalExpr d fmapEmpty [] (fst s) HMapEmpty e with
  | Some _, Sret v => (hmergeR (fst s) (HMapStr [(k,v)]), snd s)
  | _, _ => s
  end.
Proof.
  unfold step, drive, trsVModuleItem, trsVNonPortModuleItem, trsVModuleOrGenerateItem,
    trsVModuleCommonItem, trsVContAssign, trsVAssign, ctxEval, ctxfind, declfind.
  cbn [trsVAssigns]. unfold trsVAssign, ctxEval, ctxfind.
  cbn [lvposfind]. unfold declfind. cbn [hpos].
  destruct (haccessO d k); [|reflexivity].
  destruct (evalExpr _ _ _ _ _ _); [|reflexivity].
  cbn [liftToSF hfind hmove haccessO trsVAssignV trsVAssignVPos hsingle iffupds fst snd].
  unfold iffupds. cbn [fst snd]. now rewrite hmergeR_empty.
Qed.

Lemma tail_step base i :
  is_tail base i = true ->
  exists u, below base u /\ fst (step d ms i s) = hmergeR (fst s) u.
Proof.
  destruct (assignment i) as [[k e]|] eqn:A.
  { apply assignment_exact in A. subst. cbn [is_tail drive assignment].
    intro K. apply Nat.ltb_lt in K. rewrite drive_step.
    destruct (haccessO d k), (evalExpr d fmapEmpty [] (fst s) HMapEmpty e);
      try (exists HMapEmpty; split; [exact I|now rewrite hmergeR_empty]).
    exists (@HMapStr native_vids [(k,v)]). split; [constructor; [exact K|constructor]|reflexivity]. }
  unfold is_tail. rewrite A.
  repeat match goal with
    | |- context [match ?x with _ => _ end] => destruct x; try discriminate
    end.
  all: intro C; unfold step, trsVModuleItem, trsVNonPortModuleItem;
    destruct (calc _) as [[u p]|] eqn:R;
    try (exists HMapEmpty; split; [exact I|now rewrite hmergeR_empty]);
    exists u; split; [|reflexivity].
  2: { unfold trsVModuleOrGenerateItem, trsVModuleCommonItem in R. cbn [trsVStatementItem] in R.
    match type of R with context [@iterate_update _ _ _ _ ?f ?a ?b ?c ?e ?ss HMapEmpty] =>
      destruct (iterate_update f a b c e ss HMapEmpty) eqn:T; [|discriminate] end.
    pose proof (empty_block d (fst s) _ C _ T) as Z. subst. inversion R; exact I. }
  - unfold trsVModuleOrGenerateItem, trsVModuleIns in R.
    destruct (ms _) as [m|]; [|discriminate].
    unfold trsVModuleInsMTrs in R.
    destruct (trsVModuleInsMTrsInputs _ _ _ _ _ _ _) eqn:T; [|discriminate].
    destruct (liftToSF _ _) eqn:Q; [|discriminate].
    destruct (trsVModuleInsMTrsOutputs _ _ _ _ _ _ _) eqn:W; [|discriminate].
    inversion R; subst. exact (safe_outputs base d (fst s) _ _ _ _ C W).
Qed.
End Steps.

Definition bare_decl (i : @VModuleItem nat) :=
  match i with
  | VModuleItemNonPort (VNonPortModuleOrGenerateItem (VModuleOrGenerateItemCommon
    (VModuleCommonItemDecl (VModuleGenItemDeclPkg (VPkgGenItemDeclData
     (VDataDeclVarDecl (VVarDeclOne _ (VVarDeclAssignsOne (VVarDeclAssignVar _ _ None))))))))) => true
  | _ => false
  end.
Lemma decl_step d ms i s : bare_decl i = true -> step d ms i s = s.
Proof.
  unfold bare_decl. repeat match goal with
    | |- context [match ?x with _ => _ end] => destruct x; try discriminate end.
  intros _. change (iffupds s (HMapEmpty,HMapEmpty) = s).
  unfold iffupds. destruct s. cbn [fst snd]. now rewrite !hmergeR_empty.
Qed.

Lemma decl_sweep d ms xs s :
  forallb bare_decl xs = true -> sweep d ms xs s = s.
Proof.
  induction xs as [|x xs IH]; [reflexivity|].
  intros H. apply andb_true_iff in H as [K H].
  change (sweep d ms xs (step d ms x s) = s).
  rewrite decl_step by exact K. now apply IH.
Qed.
