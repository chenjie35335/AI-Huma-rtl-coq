From Coq Require Import List ZArith Bool Lia PrimString.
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

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPc.
From Huma Require Import HumaDutTrapLogic HumaDutIrqTarget HumaDutTrapPriority HumaDutWbBase.
Module CauseMux.
Definition sized w x := Build_SZ x w false.
Definition clip w x := zof (szBAnd (sized w x) (sized w (2^w-1))).
Definition neg w x := clip w (2^w-1 - clip w x).
Definition inc w x := clip w (zof (szBAdd (sized w x) (sized w 1))).
Definition mask w x y := clip w (zof (szBAnd (sized w x) (sized w y))).
Definition first w x := mask w x (inc w (neg w x)).
Definition combine x y := clip 4 (zof (szBOr (sized 4 x) (sized 4 y))).
Definition rep b := join 4 2 (join 2 1 b b) (join 2 1 b b).
Definition dup z := parts (parts z z 1 1) (parts z z 1 1) 2 2.
Definition term c x i := clip 4 (zof (szBAnd (sized 4 c) (sized 4 (dup (bitSlice x i (i+1)))))).
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation E := (ev d st).
Lemma result k w x : rd d st k = value w x -> word st k = x.
Proof. intro R. unfold word. now rewrite (WbBase.observed_pin _ _ _ _ _ R). Qed.
Lemma increase w a x :
  (w=9 \/ w=10) -> rd d st a = value w x ->
  E (RV.resize w (VExprBinOp VBinAdd (node a) (RV.lit w 1))) = value w (inc w x).
Proof.
  intros W N. unfold ev,RV.resize,RV.cast,node. cbn [evalExpr]. unfold rd in N. rewrite N.
  destruct W as [->| ->];reflexivity.
Qed.
Lemma both w e b x y :
  (w=9 \/ w=10) -> E e = value w x -> rd d st b = value w y ->
  E (RV.resize w (VExprBinOp VBinBAnd e (node b))) = value w (mask w x y).
Proof.
  intros W X I. unfold ev,RV.resize,RV.cast,node. cbn [evalExpr]. unfold rd in I. unfold ev in X.
  rewrite X,I. destruct W as [->| ->];reflexivity.
Qed.
Lemma arb w a b c pa na pb nb pc nc e x :
  (w=9 \/ w=10) ->
  row_at cells pa na = Some (assignment a w (VExprUniOp VUniNeg (RV.resize w e))) ->
  row_at cells pb nb = Some (assignment b w (VExprBinOp VBinAdd (node a) (RV.lit w 1))) ->
  row_at cells pc nc = Some (assignment c w (VExprBinOp VBinBAnd e (node b))) ->
  E e = value w x -> word st c = first w x.
Proof.
  intros W A B C X.
  assert (N : rd d st a = value w (neg w x)).
  { apply (compute _ _ H _ _ _ _ _ _ A).
    unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in X. rewrite X.
    destruct W as [->| ->];reflexivity. }
  assert (I : rd d st b = value w (inc w (neg w x))).
  { apply (compute _ _ H _ _ _ _ _ _ B).
    exact (increase w a _ W N). }
  apply (result _ w). apply (compute _ _ H _ _ _ _ _ _ C).
  exact (both w _ _ _ _ W X I).
Qed.
Lemma const_and c e x :
  E e = value 4 x -> E (RV.resize 4 (VExprBinOp VBinBAnd (RV.lit 4 c) e)) =
    value 4 (mask 4 c x).
Proof. intro X. unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in X. rewrite X. reflexivity. Qed.
Lemma item k n t c x :
  row_at cells 329 n = Some (assignment k 4 (VExprBinOp VBinBAnd (RV.lit 4 c) (rep (tap_expr 1 t)))) ->
  proper 1 t -> key t = x -> forall i, offset t = Some i ->
  rd d st k = value 4 (term c (word st x) i).
Proof.
  intros R P <- i O. pose proof (proj2 (good_tap d st H 1 t ltac:(lia) P)) as A.
  pose proof (join_value d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) A A) as J.
  pose proof (join_value d st 2 2 _ _ _ _ ltac:(lia) ltac:(lia) J J) as Y.
  apply (compute _ _ H _ _ _ _ _ _ R).
  apply const_and. unfold pick in Y. rewrite O in Y. exact Y.
Qed.
Lemma merge k p n a b x y :
  row_at cells p n = Some (assignment k 4 (VExprBinOp VBinBOr (node a) (node b))) ->
  rd d st a = value 4 x -> rd d st b = value 4 y -> rd d st k = value 4 (combine x y).
Proof.
  intros R X Y. apply (compute _ _ H _ _ _ _ _ _ R).
  unfold ev,RV.resize,RV.cast,node. cbn [evalExpr]. unfold rd in X,Y. rewrite X,Y. reflexivity.
Qed.
End Circuit.
End CauseMux.
