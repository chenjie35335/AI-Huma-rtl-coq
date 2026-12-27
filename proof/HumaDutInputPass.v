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
Module InputPass.
Section Executing.
Variables (d : State) (clk : Z).
Lemma ff_shape k w a e s : HMapStrEmpty (snd s) ->
  HMapStrEmpty (snd (NS.tick d (RV.drive clk (RV.Eqn k w true a e)) s)).
Proof.
  intro F. unfold NS.tick, RV.drive, RV.item, trsVModuleItem, trsVNonPortModuleItem,
    trsVModuleOrGenerateItem, trsVModuleCommonItem.
  cbn [RV.clocked RV.rhs RV.lhs RV.address trsVStatementItem].
  destruct (lvposfind _ _ _ _ _ _) as [pos|] eqn:L; [|exact F].
  destruct (ctxEval _ _ _ _ _ _ _); [|exact F].
  destruct (trsVAssignV _ _ _) as [u|] eqn:U; [|exact F].
  unfold iffupds. cbn [fst snd]. apply hmergeR_HMapStrEmpty; [exact F|].
  destruct a; cbn [lvposfind] in L; unfold declfind in L; cbn [hpos] in L;
    destruct (haccessO d k); try discriminate.
  - destruct (evalExpr _ _ _ _ _ _) eqn:E; [|discriminate].
    destruct (sfbits _) eqn:B; [|discriminate].
    inversion L; subst. inversion U; subst. exact I.
  - inversion L; subst. inversion U; subst. exact I.
Qed.
Lemma drive_shape e s :
  HMapStrEmpty (snd s) -> HMapStrEmpty (snd (NS.tick d (RV.drive clk e) s)).
Proof.
  destruct e as [k w [|] a e]; [apply ff_shape|].
  intro F. unfold NS.tick, RV.drive, RV.item, trsVModuleItem, trsVNonPortModuleItem,
    trsVModuleOrGenerateItem, trsVModuleCommonItem.
  cbn [RV.clocked]. destruct (trsVContAssign _ _ _ _ _ _ _) eqn:E; [|exact F].
  unfold iffupds. cbn [fst snd]. now rewrite hmergeR_empty.
Qed.
Lemma decl_shape e s :
  HMapStrEmpty (snd s) -> HMapStrEmpty (snd (NS.tick d (RV.decl e) s)).
Proof.
  intro F. change (HMapStrEmpty (hmergeR (snd s) HMapEmpty)). now rewrite hmergeR_empty.
Qed.
Lemma rows_shape xs ys s :
  HMapStrEmpty (snd s) ->
  HMapStrEmpty (snd (NS.run d (flat_map (NS.pair clk) xs ++ map (RV.drive clk) ys) s)).
Proof.
  revert s. induction xs as [|x xs IH]; intros s F.
  - revert s F. induction ys; intros s F; [exact F|]. apply IHys. now apply drive_shape.
  - apply IH. apply drive_shape. now apply decl_shape.
Qed.
Lemma one_round ins outs ps rows m s t :
  RV.circuit clk ins outs ps = Some m ->
  unpack_pages ps = Some rows ->
  Forall NS.wf (rows ++ outs) ->
  trsVModuleDecl_IFF d fmapEmpty HMapEmpty fmapEmpty m s = Sret t ->
  HMapStrEmpty (snd t) /\ exists order, Permutation outs order /\
    NS.compute d (rows ++ order) (fst s) = fst t.
Proof.
  destruct outs as [|h tl]; [discriminate|].
  unfold RV.circuit. destruct (fold_right _ _ ps) as [body|] eqn:B; [|discriminate].
  intros M R W Fix. inversion M; subst.
  apply Forall_app in W as [A C].
  apply NS.success in Fix.
  rewrite (NS.body_items _ _ _ _ _ R B), NS.output_items in Fix.
  split; [rewrite <- Fix;apply rows_shape; exact I|].
  exists (tl ++ [h]). split; [apply Permutation_cons_append|].
  unfold NS.run in Fix. rewrite fold_left_app in Fix. fold (NS.run d) in Fix.
  apply (f_equal (@fst _ _)) in Fix.
  change (fst (NS.run d (map (RV.drive clk) (tl++[h])) (NS.run d (flat_map (NS.pair clk) rows) (fst s,HMapEmpty))) = fst t) in Fix.
  rewrite NS.run_outputs, NS.run_rows in Fix by
    (try exact A; apply Forall_app; inversion C; subst; auto).
  unfold NS.compute in *. rewrite fold_left_app. exact Fix.
Qed.
End Executing.
End InputPass.
