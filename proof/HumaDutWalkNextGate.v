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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutLoadFetch HumaDutEdgeRetire.
From Huma Require Import HumaDutLoadCore HumaDutFetchLine HumaDutRobFlags HumaDutMemoryValid
  HumaDutCsrIrq HumaDutWalkBank2 HumaDutPriority HumaDutPc.
From Huma Require Import HumaDutFetchValid HumaDutWalkBank0 HumaDutWalkBank1.
From Huma Require Import HumaDutReadRoute HumaDutReadTree HumaDutArbBus.
Import LoadLogic.
Module WalkGate.
Definition satp := Tap 232800 32 (Some 31) 846 834.
Definition mode st := pick st 1 satp =? 1.
Definition enabled_i st := mode st && flag st 208516.
Definition enabled_d st := flag st 99397 && mode st.
Definition ask_d st := flag st 209290 && enabled_d st.
Definition ask_d0 st := flag st 209290 && (enabled_d st && flag st 212934).
Definition ask_i0 st := enabled_i st && flag st 208830.
Definition ok st := if enabled_i st then flag st 209065 else true.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma satp_bits : B 208733 (enabled_i st) /\ B 99402 (enabled_d st).
Proof.
  pose proof (RobFlags.bit_at _ _ H satp ltac:(vm_compute;repeat constructor;discriminate)) as M.
  pose proof (tap_bit _ _ H 208516 11 66 ltac:(vm_compute;auto)) as I.
  pose proof (tap_bit _ _ H 99397 828 352 ltac:(vm_compute;auto)) as D.
  split.
  - apply (compute _ _ H 208733 1 42 277 (VExprBinOp VBinBAnd (tap_expr 1 satp) (node 208516)) _
      ltac:(vm_compute;reflexivity)).
    unfold ev,RV.resize,RV.cast,node. cbn [evalExpr]. unfold ev in M. unfold PhysicalGuard.read in I.
    rewrite M,I. unfold enabled_i,mode. destruct (pick st 1 satp =? 1),(flag st 208516);reflexivity.
  - apply (compute _ _ H 99402 1 828 456 (VExprBinOp VBinBAnd (node 99397) (tap_expr 1 satp)) _
      ltac:(vm_compute;reflexivity)).
    unfold ev,RV.resize,RV.cast,node. cbn [evalExpr]. unfold ev in M. unfold PhysicalGuard.read in D.
    rewrite M,D. unfold enabled_d,mode. destruct (pick st 1 satp =? 1),(flag st 99397);reflexivity.
Qed.
Hypotheses (V:B 104581 true) (N:B 208728 false).
Lemma gated k p n u q r b x :
  row_at cells p n = Some (eqn k (VExprCond (node 208728) (RV.lit 1 0) (node u))) ->
  row_at cells q r = Some (PhysicalGuard.gate u 104581 b) ->
  B b x -> B k x.
Proof.
  intros X Y T. exact (gate_drop _ _ H _ _ _ _ _ _ _ X N
    (gate_and _ _ H _ _ _ _ _ _ _ Y V T)).
Qed.
Lemma queries :
  flag st 100163 = ask_d st /\ flag st 100179 = ask_d0 st /\
  flag st 100193 = enabled_i st /\ flag st 100216 = ask_i0 st /\
  word st 100065 = Z.b2z (ok st).
Proof.
  destruct satp_bits as [I D].
  pose proof (tap_bit _ _ H 209290 268 519 ltac:(vm_compute;auto)) as T.
  pose proof (gate_and d st H 99430 828 565 209290 99402 _ _ ltac:(vm_compute;reflexivity) T D) as R.
  pose proof (gate_and d st H 99377 828 563 99402 212934 _ _ ltac:(vm_compute;reflexivity) D
     (tap_bit _ _ H 212934 131 54 ltac:(vm_compute;auto))) as U.
  pose proof (gate_and d st H 99453 828 672 209290 99377 _ _ ltac:(vm_compute;reflexivity) T U) as S.
  pose proof (gate_and d st H 224610 133 469 208733 208830 _ _ ltac:(vm_compute;reflexivity) I
     (tap_bit _ _ H 208830 131 55 ltac:(vm_compute;auto))) as W.
  assert (F : B 209080 (ok st)).
  { assert (Q : good d st 1 (RV.lit 1 1) (Z.b2z true)) by (split;[cbn;lia|reflexivity]).
    exact (ReadTree.select_bit d st H 209080 161 437 208733 (node 209065) (RV.lit 1 1)
     (enabled_i st) (flag st 209065) true ltac:(vm_compute;reflexivity) I
     (ReadTree.good_bit _ _ _ _ (tap_bit _ _ H 209065 160 318 ltac:(vm_compute;auto)))
     Q). }
  split; [exact (ReadRoute.bit_value _ _ _ _ (gated 100163 828 783 99931 828 674 99430 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) R))|].
  split; [exact (ReadRoute.bit_value _ _ _ _ (gated 100179 828 892 99946 828 781 99453 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) S))|].
  split; [exact (ReadRoute.bit_value _ _ _ _ (gated 100193 161 50 99528 109 842 208733 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) I))|].
  split; [exact (ReadRoute.bit_value _ _ _ _ (gated 100216 161 52 99547 156 156 224610 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) W))|].
  pose proof (proj2 (PhysicalGuard.field _ _ _ _ (gated 100065 167 88 99570 162 366 209080 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) F))) as Z.
  unfold word. rewrite Z. reflexivity.
Qed.
End Run.
End WalkGate.
