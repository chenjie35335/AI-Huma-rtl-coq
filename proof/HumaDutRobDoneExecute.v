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
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneWinner HumaDutRobDoneGrant HumaDutRobDoneHead
 HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutInput HumaDutRetire HumaDutWbBase.
Module RobExecute.
Definition issued (l:bool) := if l then 53176 else 53154.
Definition slot (l:bool) := if l then 236673 else 236644.
Definition candidate st (l:bool) := if l then RobWinner.b st else RobWinner.a st.
Section Circuit.
Variables d st:State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma no_hold k a b c e f g h n1 n2 n3 n4 n5 n6 n7 x :
  B k x ->
  row_at cells 297 n1=Some (eqn a (VExprUniOp VUniNeg (RV.resize 1 (node k)))) ->
  row_at cells 302 n2=Some (eqn b (VExprBinOp VBinAdd (node a) (RV.lit 1 1))) ->
  row_at cells 306 n3=Some (eqn c (VExprBinOp VBinBAnd (node k) (node b))) ->
  row_at cells 297 n4=Some (eqn e (VExprUniOp VUniNot (node k))) ->
  row_at cells 309 n5=Some (eqn f (VExprBinOp VBinLOr (node e) (node c))) ->
  row_at cells 315 n6=Some (eqn g (VExprUniOp VUniNot (node f))) ->
  row_at cells 322 n7=Some (eqn h (VExprBinOp VBinLAnd (node k) (node g))) ->
  B h false.
Proof.
  intros X A D C E F G J.
  pose proof (gate_neg _ _ H _ _ _ _ _ A X) as U.
  assert (Y:B b x).
  { apply (compute _ _ H _ _ _ _ _ _ D). unfold ev,node,RV.resize,RV.cast.
    cbn [evalExpr]. unfold PhysicalGuard.read in U. rewrite U. destruct x;reflexivity. }
  pose proof (gate_and _ _ H _ _ _ _ _ _ _ C X Y) as V.
  pose proof (RobGrant.logical_not _ _ H _ _ _ _ _ E X) as Q.
  pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ F Q V) as T.
  pose proof (RobGrant.logical_not _ _ H _ _ _ _ _ G T) as P.
  pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ J X P) as R.
  destruct x;exact R.
Qed.
Lemma valid0 : B 53157 (flag st 53154).
Proof.
  pose proof (no_hold 53144 53280 53281 53282 53376 53375 53155 53156
    809 488 205 810 1 158 559 _ (tap_bit _ _ H 53144 296 113 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as X.
  exact (CsrIrq.lor _ _ H 53157 512 16 53156 53154 _ _ ltac:(vm_compute;reflexivity)
    X (tap_bit _ _ H 53154 510 1071 ltac:(vm_compute;auto))).
Qed.
Lemma valid1 : B 53179 (flag st 53176).
Proof.
  pose proof (no_hold 53166 53284 53285 53286 53380 53379 53177 53178
    815 499 215 816 4 291 690 _ (tap_bit _ _ H 53166 296 114 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as X.
  exact (CsrIrq.lor _ _ H 53179 512 82 53178 53176 _ _ ltac:(vm_compute;reflexivity)
    X (tap_bit _ _ H 53176 510 1137 ltac:(vm_compute;auto))).
Qed.
Lemma prerequisite l : candidate st l = true -> flag st (slot l)=true.
Proof.
  destruct l.
  - pose proof (CsrIrq.land d st H 53163 295 58 236673 53168 _ _ ltac:(vm_compute;reflexivity)
      (tap_bit d st H 236673 849 701 ltac:(vm_compute;auto))
      (tap_bit d st H 53168 288 67 ltac:(vm_compute;auto))) as A.
    pose proof (CsrIrq.land d st H 53166 296 114 53163 53165 _ _ ltac:(vm_compute;reflexivity)
      A (tap_bit d st H 53165 110 396 ltac:(vm_compute;auto))) as C.
    pose proof (CsrIrq.land d st H 53529 297 817 53166 56574 _ _ ltac:(vm_compute;reflexivity)
      C (tap_bit d st H 56574 118 377 ltac:(vm_compute;auto))) as D.
    change (flag st 53529=true -> flag st 236673=true).
    rewrite (ReadRoute.bit_value _ _ _ _ D),!andb_true_iff. tauto.
  - pose proof (CsrIrq.land d st H 53141 295 57 236644 53168 _ _ ltac:(vm_compute;reflexivity)
      (tap_bit d st H 236644 849 672 ltac:(vm_compute;auto))
      (tap_bit d st H 53168 288 67 ltac:(vm_compute;auto))) as A.
    pose proof (CsrIrq.land d st H 53144 296 113 53141 53143 _ _ ltac:(vm_compute;reflexivity)
      A (tap_bit d st H 53143 110 395 ltac:(vm_compute;auto))) as C.
    pose proof (CsrIrq.land d st H 53518 297 811 53144 56551 _ _ ltac:(vm_compute;reflexivity)
      C (tap_bit d st H 56551 118 376 ltac:(vm_compute;auto))) as D.
    change (flag st 53518=true -> flag st 236644=true).
    rewrite (ReadRoute.bit_value _ _ _ _ D),!andb_true_iff. tauto.
Qed.
End Circuit.
Theorem recent start env snapshots j l :
  DutTrace.legal start env snapshots (S j) ->
  candidate (fst (snapshots (S j))) l=true ->
  DutTrace.signal (env j) reset_n_id 1 1 /\ flag (fst (snapshots j)) (issued l)=true.
Proof.
  intros L C.
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (prerequisite _ _ H l C) as T.
  destruct (DutEdge.at_edge _ _ _ _ L) as [f [F U]].
  pose proof (DutEdge.previous _ _ _ _ L) as K.
  destruct (DutInput.at_edge _ _ _ _ K) as [g [G [A D]]].
  destruct (RobCapacity.reset_value _ _ _ _ K) as [b R].
  assert (X:PhysicalGuard.read g (fst (snapshots j)) 2 b)
    by exact (eq_trans (A _ _ _ Retire.reset_row) (proj2 R)).
  assert (V:word (fst (snapshots (S j))) (slot l) =
      if b then Z.b2z (flag (fst (snapshots j)) (issued l)) else 0).
  { destruct l.
    - unfold slot,issued. rewrite (RobCursor.capture _ _ _ 236673 1 329032 849 701 514 201 F U
        ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)).
      pose proof (RobHead.g _ _ G 329032 514 201 1 (node 53179) 0 b (Z.b2z (flag (fst (snapshots j)) 53176))
        ltac:(vm_compute;reflexivity) ltac:(lia) X ltac:(lia) ltac:(destruct (flag (fst (snapshots j)) 53176);cbn;lia)
        (valid1 _ _ G)) as W.
      unfold word at 1. rewrite (WbBase.observed_pin _ _ _ _ _ W). reflexivity.
    - unfold slot,issued. rewrite (RobCursor.capture _ _ _ 236644 1 329236 849 672 514 167 F U
        ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)).
      pose proof (RobHead.g _ _ G 329236 514 167 1 (node 53157) 0 b (Z.b2z (flag (fst (snapshots j)) 53154))
        ltac:(vm_compute;reflexivity) ltac:(lia) X ltac:(lia) ltac:(destruct (flag (fst (snapshots j)) 53154);cbn;lia)
        (valid0 _ _ G)) as W.
      unfold word at 1. rewrite (WbBase.observed_pin _ _ _ _ _ W). reflexivity. }
  unfold flag in T. rewrite V in T. destruct b;[|discriminate]. split; [exact R|].
  destruct (flag (fst (snapshots j)) (issued l));[reflexivity|discriminate].
Qed.
End RobExecute.
