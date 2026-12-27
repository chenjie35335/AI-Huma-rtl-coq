From Coq Require Import List ZArith Bool Lia PrimString Permutation.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutInputPass HumaDutInputState HumaDutInput HumaDutFrame.
Module EdgePass.
Section Sweep.
Variables (d : State) (clk : Z).
Definition tick e := NS.tick d (RV.drive clk e).
Definition walk xs := fold_left (fun s e => tick e s) xs.
Lemma no_decl e s : NS.tick d (RV.decl e) s = s.
Proof.
  change ((hmergeR (fst s) HMapEmpty, hmergeR (snd s) HMapEmpty) = s).
  rewrite !hmergeR_empty. now destruct s.
Qed.
Lemma rows_walk xs s : NS.run d (flat_map (NS.pair clk) xs) s = walk xs s.
Proof.
  revert s. induction xs as [|x xs IH]; intro s; [reflexivity|].
  change (NS.run d (flat_map (NS.pair clk) xs) (tick x (NS.tick d (RV.decl x) s)) = walk xs (tick x s)).
  now rewrite no_decl, IH.
Qed.
Lemma outs_walk xs s : NS.run d (map (RV.drive clk) xs) s = walk xs s.
Proof.
  revert s. induction xs as [|x xs IH]; intro s; [reflexivity|].
  exact (IH (tick x s)).
Qed.
Lemma walk_frame xs s k :
  ~In k (map RV.lhs xs) -> HMapStrEmpty (snd s) ->
  hfind [HEltVid k] (snd (walk xs s)) = hfind [HEltVid k] (snd s).
Proof.
  revert s. induction xs as [|e xs IH]; intros s N F; [reflexivity|].
  change (hfind [HEltVid k] (snd (walk xs (tick e s))) = hfind [HEltVid k] (snd s)).
  cbn [map In] in N. apply Decidable.not_or in N as [A B].
  rewrite IH by (try assumption;apply InputPass.drive_shape; exact F).
  destruct e as [x w [|] a e]; unfold tick, NS.tick, RV.drive, RV.item, trsVModuleItem,
    trsVNonPortModuleItem, trsVModuleOrGenerateItem, trsVModuleCommonItem.
  2: { cbn [RV.clocked]. destruct (trsVContAssign _ _ _ _ _ _ _); [|reflexivity].
       unfold iffupds. cbn [fst snd]. now rewrite hmergeR_empty. }
  cbn [RV.clocked RV.rhs RV.lhs RV.address trsVStatementItem].
  destruct (lvposfind _ _ _ _ _ _) as [pos|] eqn:L; [|reflexivity].
  destruct (ctxEval _ _ _ _ _ _ _); [|reflexivity].
  destruct (trsVAssignV _ _ _) as [u|] eqn:U; [|reflexivity].
  unfold iffupds. cbn [fst snd].
  assert (M : exists v, u = HMapStr [(x,v)]).
  { destruct a; cbn [lvposfind] in L; unfold declfind in L; cbn [hpos] in L;
      destruct (haccessO d x); try discriminate.
    - destruct (evalExpr _ _ _ _ _ _) eqn:E; [|discriminate].
      destruct (sfbits _) eqn:H; [|discriminate].
      inversion L; subst. inversion U; subst. eexists; reflexivity.
    - inversion L; subst. inversion U; subst. eexists; reflexivity. }
  destruct M as [uval ->]. rewrite hmergeR_hfind by (try exact F;exact I).
  cbn [hfind hmove haccessO haccessV].
  destruct (@vid_eqb RV.ids RV.ops k x) eqn:E; [|reflexivity].
  apply vid_eqb_eq in E. subst. elim A. reflexivity.
Qed.

Lemma scalar_update e s v :
  HMapStrEmpty (snd s) -> NS.declared d (RV.lhs e) ->
  RV.clocked e = true -> RV.address e = None -> NS.rhs d (fst s) e = Sret v ->
  hfind [HEltVid (RV.lhs e)] (snd (tick e s)) = Some v.
Proof.
  destruct e as [x w [|] a e]; [|discriminate]. cbn [RV.address RV.lhs].
  intros F [t D] _ -> E.
  unfold tick, NS.tick, RV.drive, RV.item, trsVModuleItem, trsVNonPortModuleItem,
    trsVModuleOrGenerateItem, trsVModuleCommonItem.
  cbn [RV.clocked RV.rhs RV.lhs RV.address trsVStatementItem lvposfind].
  unfold declfind,ctxEval,ctxfind. cbn [hpos]. rewrite D.
  unfold NS.rhs in E. cbn [RV.rhs] in E. destruct s as [st a]. cbn [fst snd] in E |- *. rewrite E.
  change (hfind [HEltVid x] (hmergeR a (HMapStr [(x,v)])) = Some v).
  rewrite hmergeR_hfind by (try exact F;exact I).
  cbn [hfind hmove haccessO haccessV]. now rewrite vid_eqb_refl.
Qed.

(* Uniqueness makes every individual combinational update a no-op at
   the fixed point, including in the presence of repeated map entries. *)
Lemma stable xs s :
  NoDup (map RV.lhs xs) -> NS.compute d xs s = s ->
  Forall (fun e => NS.write d s e = s) xs.
Proof.
  induction xs as [|e xs IH]; intros N Fix; [constructor|].
  inversion N as [|? ? Fresh Rest]; subst.
  change (NS.compute d xs (NS.write d s e) = s) in Fix.
  assert (A : NS.write d s e = s).
  { unfold NS.write in Fix |- *. destruct (NS.val d s e) as [v|]; [|reflexivity].
    apply NS.absorbed.
    - rewrite <- Fix at 1. apply NS.preserved; [exact Fresh|apply NS.after_write; auto].
    - rewrite <- Fix at 1. rewrite NS.frame by (try exact Fresh;destruct s;exact I).
      destruct s; try (cbn [hmergeR hfind hmove haccessO haccessV]; now rewrite vid_eqb_refl).
      rewrite hmergeR_hfind by exact I.
      cbn [hfind hmove haccessO haccessV]. now rewrite vid_eqb_refl. }
  constructor; [exact A|]. rewrite A in Fix. exact (IH Rest Fix).
Qed.
Lemma in_walk xs e s v :
  NoDup (map RV.lhs xs) -> Forall NS.wf xs ->
  Forall (fun x => NS.write d (fst s) x = fst s) xs ->
  In e xs -> HMapStrEmpty (snd s) -> NS.declared d (RV.lhs e) ->
  RV.clocked e = true -> RV.address e = None -> NS.rhs d (fst s) e = Sret v ->
  hfind [HEltVid (RV.lhs e)] (snd (walk xs s)) = Some v.
Proof.
  revert s. induction xs as [|x xs IH]; intros s N W Z I F D B A E; [contradiction|].
  inversion N as [|? ? Fresh Rest]; subst. apply Forall_cons_iff in W as [W R].
  apply Forall_cons_iff in Z as [X T].
  change (hfind [HEltVid (RV.lhs e)] (snd (walk xs (tick x s))) = Some v).
  pose proof (InputPass.drive_shape d clk x s F) as G.
  destruct I as [-> | I].
  - rewrite walk_frame by assumption. exact (scalar_update _ _ _ F D B A E).
  - assert (Y : fst (tick x s) = fst s) by exact (eq_trans (NS.drive d clk x s W) X).
    destruct (tick x s) as [st u] eqn:Q. cbn [fst] in Y. subst st.
    assert (G0 : HMapStrEmpty u) by (unfold tick in Q; rewrite Q in G; exact G).
    exact (IH (fst s,u) Rest R T I G0 D B A E).
Qed.

Lemma scalar_fixed ins outs ps rows m s e v :
  RV.circuit clk ins outs ps = Some m ->
  unpack_pages ps = Some rows ->
  Forall NS.wf (rows ++ outs) -> NoDup (map RV.lhs (rows ++ outs)) ->
  trsVModuleDecl_IFF d fmapEmpty HMapEmpty fmapEmpty m s = Sret s ->
  In e rows -> NS.declared d (RV.lhs e) ->
  RV.clocked e = true -> RV.address e = None -> NS.rhs d (fst s) e = Sret v ->
  hfind [HEltVid (RV.lhs e)] (snd s) = Some v.
Proof.
  destruct outs as [|h tl]; [discriminate|].
  unfold RV.circuit. destruct (fold_right _ _ ps) as [body|] eqn:B; [|discriminate].
  intros M R W N Fix I D C A E. inversion M; subst m.
  apply NS.success in Fix.
  rewrite (NS.body_items _ _ _ _ _ R B), NS.output_items in Fix.
  unfold NS.run in Fix. rewrite fold_left_app in Fix.
  let start := constr:((fst s,HMapEmpty) : IFF) in
  change (NS.run d (map (RV.drive clk) (tl++[h]))
       (NS.run d (flat_map (NS.pair clk) rows) start) = s) in Fix.
  pose proof (Permutation_app_head rows (Permutation_cons_append tl h)) as P.
  pose proof (Permutation_NoDup (Permutation_map RV.lhs P) N) as ND.
  pose proof (Permutation_Forall P W) as WF.
  apply Forall_app in W as [Rows Out].
  assert (K : NS.compute d (rows ++ tl ++ [h]) (fst s) = fst s).
  { apply (f_equal (@fst _ _)) in Fix.
    rewrite NS.run_outputs, NS.run_rows in Fix by
      (try exact Rows; apply Forall_app; inversion Out; subst; auto).
    unfold NS.compute in *. rewrite fold_left_app. exact Fix. }
  rewrite outs_walk, rows_walk in Fix. unfold walk in Fix. rewrite <- fold_left_app in Fix.
  rewrite <- Fix at 1.
  exact (in_walk _ e (fst s,HMapEmpty) _ ND WF (stable _ _ ND K) (in_or_app _ _ _ (or_introl I))
    Logic.I D C A E).
Qed.
End Sweep.
End EdgePass.
