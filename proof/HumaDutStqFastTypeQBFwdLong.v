From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore.
Import Frame NativeStore.
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutLoadCore.

From Huma Require Import HumaDutStqWrite.
Import StqWrite.
From Huma Require Import HumaDutReadZero.
Import ReadZero.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutStqDataMerge.
Import StqDataMerge.

Import LoadLogic.
From Huma Require Import HumaDutStqFastGate HumaDutExMulResult.
From Huma Require Import HumaDutExDiv HumaDutExDivSign HumaDutExDivWin HumaDutExDivBus
 HumaDutExMulWinner HumaDutStqFastTypeQBFwdGate.
Module StqFastTypeQBFwdLong.
Import StqFastGate.

Import StqFastTypeQBFwdGate.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma mul0 a : StqDataMerge.hit st a (feed 26)=true ->
 flag st 53196=true /\ StqWrite.cut (word st 53201) 145 1=1.
Proof.
 intro G. destruct (grant26 _ _ _ H G) as [C D].

  pose proof (tap_bit _ _ H 52768 296 94 ltac:(vm_compute;auto)) as X.
  pose proof (tap_bit _ _ H 52753 296 93 ltac:(vm_compute;auto)) as Y.
  pose proof (tap_bit _ _ H 56672 339 143 ltac:(vm_compute;auto)) as Z. rewrite C in Z.
  assert (U:B 53196 true).
  { apply (Frame.compute _ _ H 53196 1 343 2
      (VExprUniOp VUniOr (join 3 2 (node 52768) (join 2 1 (node 52753) (node 56672)))) 1
      ltac:(vm_compute;reflexivity)).
    unfold ev,node,join,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in X,Y,Z.
    rewrite X,Y,Z. destruct (flag st 52768),(flag st 52753);reflexivity. }

 split;[exact (ReadRoute.bit_value _ _ _ _ U)|].
 pose proof (ExMulWinner.winner53201 _ _ H C) as W.
 change (word st 53201=ExMulResult.packet193 (word st 56672) (word st 56669)) in W.
 rewrite W. exact (eq_trans (proj1 (proj2 (proj2 (ExMulResult.projection _ _)))) D).
Qed.
Lemma mul2 a : StqDataMerge.hit st a (feed 21)=true ->
 flag st 53215=true /\ StqWrite.cut (word st 53218) 145 1=1.
Proof.
 intro G. destruct (grant21 _ _ _ H G) as [C D].

  pose proof (tap_bit _ _ H 52840 296 98 ltac:(vm_compute;auto)) as Y.
  pose proof (tap_bit _ _ H 56756 339 154 ltac:(vm_compute;auto)) as Z. rewrite C in Z.
  assert (U:B 53215 true).
  { apply (Frame.compute _ _ H 53215 1 343 5
      (VExprUniOp VUniOr (join 2 1 (node 52840) (node 56756))) 1 ltac:(vm_compute;reflexivity)).
    unfold ev,node,join,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in Y,Z.
    rewrite Y,Z. destruct (flag st 52840);reflexivity. }

 split;[exact (ReadRoute.bit_value _ _ _ _ U)|].
 pose proof (ExMulWinner.winner53218 _ _ H C) as W.
 change (word st 53218=ExMulResult.packet193 (word st 56756) (word st 56752)) in W.
 rewrite W. exact (eq_trans (proj1 (proj2 (proj2 (ExMulResult.projection _ _)))) D).
Qed.

Import ExDiv ExDivSign ExDivWin ExDivBus.
Lemma division c a p w : wired c p w -> priority c a ->
 sel st (done c)=true -> word st (ReadZero.id (we p))=1 ->
 sel st (any a)=true /\ StqWrite.cut (word st (ReadZero.id (packed w))) 145 1=1.
Proof.
 intros W P C E. split;[exact (proj2 (selected _ _ H _ _ P C))|].
 rewrite (packed_correct _ _ H _ _ _ _ W P C).
 exact (eq_trans (upper_field _ _ H c p w 0 1 (direct (we p) 1)
      W ltac:(lia) ltac:(lia) ltac:(lia) eq_refl) E).
Qed.
Lemma div0 a : StqDataMerge.hit st a (feed 23)=true ->
 flag st 53207=true /\ StqWrite.cut (word st 53210) 145 1=1.
Proof.
 intro G. destruct (grant23 _ _ _ H G) as [C D].
 exact (division _ _ _ _ ExDivBus.checked0 ExDivWin.checked0 C D).
Qed.
Lemma div1 a : StqDataMerge.hit st a (feed 19)=true ->
 flag st 53223=true /\ StqWrite.cut (word st 53226) 145 1=1.
Proof.
 intro G. destruct (grant19 _ _ _ H G) as [C D].
 exact (division _ _ _ _ ExDivBus.checked1 ExDivWin.checked1 C D).
Qed.
End Circuit.
End StqFastTypeQBFwdLong.
