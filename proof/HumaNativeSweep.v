From Coq Require Import List ZArith Bool PrimString Lia Permutation.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaRTLIL HumaCircuit.
From Huma Require Import HumaNative HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Module NS.
Section Model.
Variable d : State.
Definition tick (i : @VModuleItem Z) (s : IFF) :=
  match trsVModuleItem d fmapEmpty HMapEmpty fmapEmpty i s with
  | Sret t => t | Fail _ => s end.
Definition run (xs : list (@VModuleItem Z)) := fold_left (fun s i => tick i s) xs.
Fixpoint items (xs : @VModuleItems Z) :=
  match xs with
  | VModuleItemsOne i => [i]
  | VModuleItemsCons i tail => i :: items tail
  end.
Lemma success xs s out :
  trsVModuleItems d fmapEmpty HMapEmpty fmapEmpty xs s = Sret out ->
  run (items xs) s = out.
Proof.
  revert s. induction xs; intros s E; cbn [trsVModuleItems] in E.
  - unfold run, tick. cbn [items fold_left]. now rewrite E.
  - apply IHxs. unfold tick. destruct (trsVModuleItem _ _ _ _ i s); exact E.
Qed.
Definition rhs s e := evalExpr d fmapEmpty [] s HMapEmpty (RV.rhs e).
Definition val s e :=
  if RV.clocked e then None else
  match haccessO d (RV.lhs e), rhs s e with
  | Some _, Sret v => Some v
  | _, _ => None end.
Definition write (s : State) e :=
  match val s e with
  | Some v => hmergeR s (HMapStr [(RV.lhs e,v)]) | _ => s end.
Definition wf e := RV.clocked e = false -> RV.address e = None.
Lemma ff clk k w a e s :
  fst (tick (RV.drive clk (RV.Eqn k w true a e)) s) = fst s.
Proof.
  unfold tick, RV.drive, RV.item, trsVModuleItem, trsVNonPortModuleItem,
    trsVModuleOrGenerateItem, trsVModuleCommonItem.
  cbn [RV.clocked RV.rhs RV.lhs RV.address trsVStatementItem].
  destruct (lvposfind _ _ _ _ _ _); [|reflexivity].
  destruct (ctxEval _ _ _ _ _ _ _); [|reflexivity].
  destruct (trsVAssignV _ _ _); [|reflexivity].
  unfold iffupds. cbn [fst snd]. now rewrite hmergeR_empty.
Qed.
Lemma drive clk e s : wf e ->
  fst (tick (RV.drive clk e) s) = write (fst s) e.
Proof.
  destruct e as [k w [|] a e]; [intros; apply ff|].
  intro H. specialize (H eq_refl). cbn in H. subst a.
  unfold tick, RV.drive, RV.item, trsVModuleItem, trsVNonPortModuleItem,
    trsVModuleOrGenerateItem, trsVModuleCommonItem, trsVContAssign, write, val, rhs.
  cbn [RV.clocked RV.address RV.rhs RV.lhs trsVAssigns].
  unfold trsVAssign, ctxEval, ctxfind. cbn [lvposfind]. unfold declfind. cbn [hpos].
  destruct (haccessO d k); [|reflexivity].
  destruct (evalExpr _ _ _ _ _ _); [|reflexivity].
  reflexivity.
Qed.
Lemma no_decl e s : fst (tick (RV.decl e) s) = fst s.
Proof.
  unfold tick, RV.decl, RV.item, trsVModuleItem, trsVNonPortModuleItem,
    trsVModuleOrGenerateItem, trsVModuleCommonItem.
  change (fst (hmergeR (fst s) HMapEmpty, hmergeR (snd s) HMapEmpty) = fst s).
  cbn. now rewrite hmergeR_empty.
Qed.
Definition compute := fold_left write.
Definition consistent s e := forall v, val s e = Some v -> sfind (RV.lhs e) s = Sret v.

Lemma frame xs k s : HMapStrEmpty s -> ~In k (map RV.lhs xs) ->
  hfind [HEltVid k] (compute xs s) = hfind [HEltVid k] s.
Proof.
  revert s. induction xs as [|e xs IH]; intros s F U; [reflexivity|].
  cbn [map In] in U. apply Decidable.not_or in U as [N U].
  change (hfind [HEltVid k] (compute xs (write s e)) = hfind [HEltVid k] s).
  unfold write at 1. destruct (val s e); [|now apply IH].
  rewrite IH by (try assumption;try (apply hmergeR_HMapStrEmpty; [exact F|exact I])).
  rewrite hmergeR_hfind by (try assumption; exact I).
  cbn [hfind hmove haccessO haccessV]. destruct (@vid_eqb RV.ids RV.ops k (RV.lhs e)) eqn:E; auto.
  apply vid_eqb_eq in E. congruence.
Qed.
(* Even a malformed external map with repeated keys cannot invalidate
   a fixed point. Every occurrence of a driven key is overwritten. *)
Definition agrees k (v : State) (s : State) :=
  match s with
  | HMapStr xs => Forall (fun p => fst p = k -> snd p = v) xs
  | _ => True
  end.
Lemma after_write k j v u s :
  (k = j /\ v = u \/ k <> j /\ agrees k v s) ->
  agrees k v (hmergeR s (HMapStr [(j,u)])).
Proof.
  destruct s as [| | |xs]; cbn [hmergeR agrees].
  all: try (intros H; constructor; [cbn;intuition congruence|constructor]).
  intro H. apply Forall_app. split.
  - induction xs as [|[i a] xs IH]; [constructor|].
    cbn [hbinUStr1 find fst]. constructor.
    + cbn [fst snd]. intro E. subst i.
      destruct (@vid_eqb RV.ids RV.ops k j) eqn:K.
      * apply vid_eqb_eq in K. cbn. intuition congruence.
      * destruct H as [[-> _]|[_ F]]; [rewrite vid_eqb_refl in K; discriminate|].
        inversion F; subst. auto.
    + apply IH. destruct H as [H|[N F]]; [now left|].
      right. inversion F; auto.
  - apply Forall_forall. intros p P. apply filter_In in P as [[<-|[]] _].
    cbn. intuition congruence.
Qed.
Lemma preserved k v xs s :
  ~In k (map RV.lhs xs) -> agrees k v s -> agrees k v (compute xs s).
Proof.
  revert s. induction xs as [|e xs IH]; intros s U A; [exact A|].
  cbn [map In] in U. apply Decidable.not_or in U as [N U].
  apply (IH (write s e) U). unfold write. destruct (val s e); [|exact A].
  apply after_write. right. auto.
Qed.
Lemma absorbed k v s :
  agrees k v s -> hfind [HEltVid k] s = Some v ->
  hmergeR s (HMapStr [(k,v)]) = s.
Proof.
  destruct s as [| | |xs]; try discriminate.
  cbn [agrees hmergeR hfind hmove haccessO]. intros A H.
  assert (B : existsb (fun p => @vid_eqb RV.ids RV.ops (fst p) k) xs = true).
  { clear A. induction xs as [|[i a] xs IH]; [discriminate|].
    cbn [haccessV] in H. cbn [existsb fst].
    destruct (@vid_eqb RV.ids RV.ops k i) eqn:E.
    - apply vid_eqb_eq in E. subst. now rewrite vid_eqb_refl.
    - rewrite IH by exact H. now rewrite orb_true_r. }
  unfold hbinUStr2. cbn [filter fst]. rewrite B. cbn [negb]. rewrite app_nil_r.
  f_equal. clear H B. induction A as [|[i a] xs P _ IH]; [reflexivity|].
  cbn [hbinUStr1 find fst]. rewrite IH. destruct (@vid_eqb RV.ids RV.ops i k) eqn:E; [|reflexivity].
  apply vid_eqb_eq in E. specialize (P E). cbn in P. now subst.
Qed.
Lemma sweep_fixed xs s :
  NoDup (map RV.lhs xs) -> compute xs s = s -> Forall (consistent s) xs.
Proof.
  induction xs as [|e xs IH]; intros N Fix; [constructor|].
  inversion N as [|? ? Fresh Rest]; subst.
  change (compute xs (write s e) = s) in Fix.
  unfold write at 1 in Fix. unfold consistent.
  destruct (val s e) as [v|] eqn:V.
  - assert (Y : hfind [HEltVid (RV.lhs e)] s = Some v).
    { rewrite <- Fix at 1. rewrite frame by
        (try assumption; destruct s; exact I).
      destruct s; try (cbn [hmergeR hfind hmove haccessO haccessV]; now rewrite vid_eqb_refl).
      rewrite hmergeR_hfind by exact I.
      cbn [hfind hmove haccessO haccessV]. now rewrite vid_eqb_refl. }
    constructor.
    + intros w E. rewrite V in E. inversion E; subst. unfold sfind. now rewrite Y.
    + apply IH; [assumption|].
      assert (A : hmergeR s (HMapStr [(RV.lhs e,v)]) = s).
      { apply absorbed; [|exact Y]. rewrite <- Fix at 1.
        apply preserved; [exact Fresh|apply after_write; auto]. }
      now rewrite A in Fix.
  - constructor; [intros w E; congruence|now apply IH].
Qed.
Definition pair clk e := [RV.decl e;RV.drive clk e].
Lemma run_rows clk xs s :
  Forall wf xs ->
  fst (run (flat_map (pair clk) xs) s) = compute xs (fst s).
Proof.
  revert s. induction xs as [|e xs IH]; intros s W; [reflexivity|].
  inversion W; subst. cbn [flat_map pair app].
  unfold run, compute. cbn [fold_left]. fold run compute.
  rewrite IH, drive, no_decl by assumption. reflexivity.
Qed.
Lemma run_outputs clk xs s :
  Forall wf xs ->
  fst (run (map (RV.drive clk) xs) s) = compute xs (fst s).
Proof.
  revert s. induction xs as [|e xs IH]; intros s W; [reflexivity|].
  inversion W; subst. cbn [map].
  unfold run, compute. cbn [fold_left]. fold run compute.
  rewrite IH, drive by assumption. reflexivity.
Qed.
Lemma body_items clk pages tail body rows :
  unpack_pages pages = Some rows ->
  fold_right (RV.add_page clk) (Some tail) pages = Some body ->
  items body = flat_map (pair clk) rows ++ items tail.
Proof.
  unfold unpack_pages. revert rows body.
  induction pages as [|p pages IH]; intros rows body R B.
  - inversion R; inversion B; subst. reflexivity.
  - cbn [fold_right] in R,B. unfold RV.add_page at 1 in B.
    destruct (RV.decode p) as [es|]; [|discriminate].
    match type of R with context [match ?q with Some _ => _ | _ => _ end] =>
      destruct q as [ys|] eqn:Q end; [|discriminate].
    destruct (fold_right (RV.add_page clk) (Some tail) pages) as [rest|] eqn:T; [|discriminate].
    inversion R; inversion B; subst.
    rewrite flat_map_app, <- app_assoc, <- (IH ys rest eq_refl eq_refl).
    clear B R. induction es; cbn [fold_right flat_map pair items app]; [reflexivity|now rewrite IHes].
Qed.
Lemma output_items clk h tl :
  items (fold_right (fun e acc => VModuleItemsCons (RV.drive clk e) acc)
    (VModuleItemsOne (RV.drive clk h)) tl) = map (RV.drive clk) (tl ++ [h]).
Proof. induction tl; cbn [items fold_right map app]; congruence. Qed.
Lemma circuit_fixed clk ins outs ps rows m t :
  RV.circuit clk ins outs ps = Some m ->
  unpack_pages ps = Some rows ->
  Forall wf (rows ++ outs) ->
  trsVModuleDecl_IFF d fmapEmpty HMapEmpty fmapEmpty m t = Sret t ->
  exists order, Permutation.Permutation outs order /\ compute (rows ++ order) (fst t) = fst t.
Proof.
  destruct outs as [|h tl]; [discriminate|].
  unfold RV.circuit. destruct (fold_right _ _ ps) as [body|] eqn:B; [|discriminate].
  intros M R W Fix. inversion M; subst.
  apply Forall_app in W as [A C].
  apply success in Fix.
  rewrite (body_items _ _ _ _ _ R B), output_items in Fix.
  exists (tl ++ [h]). split; [apply Permutation.Permutation_cons_append|].
  unfold run in Fix. rewrite fold_left_app in Fix. fold run in Fix.
  apply (f_equal (@fst _ _)) in Fix.
  rewrite run_outputs, run_rows in Fix by
    (try exact A; apply Forall_app; inversion C; subst; auto).
  unfold compute in *. rewrite fold_left_app. exact Fix.
Qed.
End Model.
Lemma row_in ps rows p n e :
  unpack_pages ps = Some rows -> row_at ps p n = Some e -> In e rows.
Proof.
  unfold unpack_pages,row_at. revert rows p.
  induction ps as [|pg ps IH]; intros rows [|p] R H; try discriminate.
  all: cbn [fold_right] in R; destruct (RV.decode pg) as [es|] eqn:E; try discriminate;
    match type of R with context [match ?q with Some _ => _ | _ => _ end] =>
      destruct q as [ys|] eqn:Q end; try discriminate;
    inversion R; subst; apply in_or_app.
  - left. cbn [nth_error] in H. rewrite E in H. eapply nth_error_In; eauto.
  - right. exact (IH ys p eq_refl H).
Qed.

Definition drivers d s ps :=
  forall p n e, row_at ps p n = Some e -> consistent d s e.
Local Opaque cells outputs inputs unpack_pages RV.circuit declsVModuleDecl.
Lemma settled m ins outs rows t :
  generated_module = Some m -> unpack_pages inputs = Some ins ->
  unpack_pages outputs = Some outs -> unpack_pages cells = Some rows ->
  Forall wf (rows ++ outs) -> NoDup (map RV.lhs (rows ++ outs)) ->
  DutTrace.evaluate m t = Sret t ->
  drivers (declsVModuleDecl m) (fst t) cells /\
  drivers (declsVModuleDecl m) (fst t) outputs.
Proof.
  intros M I O R W N F.
  unfold generated_module, packed_circuit in M. rewrite I,O in M.
  destruct (circuit_fixed _ _ _ _ _ _ _ _ M R W F) as [ys [P E]].
  pose proof (Permutation_app_head rows P) as Q.
  pose proof (Permutation_NoDup (Permutation_map RV.lhs Q) N) as ND.
  pose proof (sweep_fixed _ _ _ ND E) as S.
  pose proof (proj1 (Forall_forall _ _) S) as All.
  split; intros p n e A; apply (All e); apply (Permutation_in e Q); apply in_or_app.
  - left. exact (row_in _ _ _ _ _ R A).
  - right. exact (row_in _ _ _ _ _ O A).
Qed.
Definition declared d k := exists t, haccessO d k = Some t.
Lemma driver_value d s ps p n e v :
  drivers d s ps -> row_at ps p n = Some e -> RV.clocked e = false ->
  declared d (RV.lhs e) -> rhs d s e = Sret v -> sfind (RV.lhs e) s = Sret v.
Proof.
  intros D R A [t L] V. apply (D p n e R v). unfold val. now rewrite A,L,V.
Qed.
Definition layout d i :=
  match pin_pair i with
  | Some (_,_,k,_,v,_) => declared d k /\ declared d v
  | None => False
  end.
Theorem observed d s i :
  drivers d s cells -> drivers d s outputs -> (17 <= i <= 70)%nat ->
  layout d i -> port_observation d s i ->
  Forall (DutTrace.guarded s) (nth i checker_ports []).
Proof.
  intros C O L. pose proof (pairs_exact i L) as H.
  unfold port_observation, layout, tagged in *.
  destruct (pin_pair i) as [[[[[[p n] k] g] v] e]|]; [|contradiction].
  destruct H as [I [F T]]. intros [K V] [R P].
  rewrite (nth_error_nth _ _ [] I). constructor; [|constructor].
  intro A. split; [change (0 <= 1 < 2); lia|].
  pose proof (driver_value _ _ _ _ _ _ _ C F eq_refl K
    (boundary_pass d s e (P A))) as E.
  change (sfind k s = one 1) in E.
  change (sfind v s = one 1).
  apply (driver_value _ _ _ _ _ _ _ O T eq_refl V).
  unfold rhs, eqn, RV.resize, RV.cast, node. cbn [RV.rhs evalExpr]. now rewrite R,E.
Qed.
End NS.
Print Assumptions NS.observed.
Module Shape.
Lemma token_wf c m n s t : Forall NS.wf (snd s) -> RV.token c m n s = Some t ->
  Forall NS.wf (snd t).
Proof.
  destruct s as [es rows]. intros W E. unfold RV.token in E.
  repeat match type of E with
  | context [match ?q with _ => _ end] => destruct q; try discriminate
  end; inversion E; subst; cbn [snd] in *; try exact W;
    constructor. all: try exact W. all: unfold NS.wf; cbn; congruence.
Qed.
Lemma scan_wf p fuel i m n s xs :
  Forall NS.wf (snd s) -> RV.scan p fuel i m n s = Some xs -> Forall NS.wf xs.
Proof.
  revert i m n s. induction fuel as [|f IH]; intros i m n s W E.
  - destruct s as [[|a es] rows]; inversion E; subst.
    rewrite rev_append_rev, app_nil_r. now apply Forall_rev.
  - cbn [RV.scan] in E.
    do 3 (match type of E with
    | context [if ?b then _ else _] => destruct b; [eapply IH; [exact W|exact E]|]
    end).
    destruct (RV.token _ _ _ _) eqn:T; [|discriminate].
    eapply IH; [eapply token_wf; [exact W|exact T]|exact E].
Qed.
Lemma pages_wf ps xs : unpack_pages ps = Some xs -> Forall NS.wf xs.
Proof.
  unfold unpack_pages. revert xs. induction ps as [|p ps IH]; intros xs E.
  - inversion E; constructor.
  - cbn [fold_right] in E. destruct (RV.decode p) eqn:D; [|discriminate].
    destruct (fold_right _ _ ps); [|discriminate]. inversion E; subst.
    apply Forall_app. split; [eapply scan_wf; [|exact D]; constructor|now apply IH].
Qed.
End Shape.
