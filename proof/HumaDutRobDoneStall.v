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
From Huma Require Import HumaDutRobDoneTally HumaDutRobDoneGrant.
Module RobStall.
Import RobTally.
Definition allowed := [223706;223721;223741;223760;223779;223798;223818;223840].
Definition block := [223710;223727;223745;223764;223783;223802;223823].
Definition clear st i := forall k, (k<i)%nat -> flag st (nth k block 0) = false.
Section Circuit.
Variables d st:State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma override_gate i a b c x y n1 n2 n3 p q u v :
  (i<7)%nat -> located 436 (949+i) (nth i allowed 0) 1 ->
  located p q x 1 -> located u v y 1 ->
  row_at cells 440 n1 = Some (eqn a (VExprUniOp VUniNot (node (nth i allowed 0)))) ->
  row_at cells 444 n2 = Some (eqn b (VExprBinOp VBinLOr (node a) (node x))) ->
  row_at cells 447 n3 = Some (eqn c (VExprBinOp VBinLOr (node b) (node y))) ->
  row_at cells 451 (203+i) = Some (eqn (nth i block 0) (VExprBinOp VBinLAnd (raw i) (node c))) ->
  flag st (nth i block 0) = false -> offer st i = true -> flag st (nth i allowed 0) = true.
Proof.
  intros I L X Y A R T W.
  pose proof (RobGrant.logical_not d st H _ _ _ _ _ A (tap_bit d st H _ _ _ L)) as G.
  pose proof (CsrIrq.lor d st H _ _ _ _ _ _ _ R G (tap_bit d st H _ _ _ X)) as F.
  pose proof (CsrIrq.lor d st H _ _ _ _ _ _ _ T F (tap_bit d st H _ _ _ Y)) as M.
  assert (Q:B (nth i block 0)
    (offer st i && ((negb (flag st (nth i allowed 0)) || flag st x) || flag st y))).
  { pose proof (offered d st H i ltac:(lia)) as V.
    apply (compute _ _ H _ _ _ _ _ _ W). unfold ev,RV.resize,RV.cast. cbn [evalExpr].
    unfold ev in V. rewrite V. unfold node. cbn [evalExpr]. unfold PhysicalGuard.read in M.
    rewrite M. destruct (offer st i),((_ || _) || _);reflexivity. }
  rewrite (ReadRoute.bit_value _ _ _ _ Q), andb_false_iff,!orb_false_iff,negb_false_iff.
  intuition congruence.
Qed.
Lemma admitted i : (i<7)%nat -> flag st (nth i block 0) = false ->
  offer st i = true -> flag st (nth i allowed 0) = true.
Proof.
  intro I.
  destruct i; [exact (override_gate 0 223707 223708 223709 219858 219897 591 23 437 2 399 2 413 ltac:(lia)
    ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity))|].
  destruct i; [exact (override_gate 1 223722 223723 223726 219899 219938 614 75 566 2 614 2 628 ltac:(lia)
    ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity))|].
  destruct i; [exact (override_gate 2 223742 223743 223744 219940 219978 615 76 567 2 835 2 849 ltac:(lia)
    ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity))|].
  destruct i; [exact (override_gate 3 223761 223762 223763 219981 220019 616 77 568 2 1062 2 1076 ltac:(lia)
    ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity))|].
  destruct i; [exact (override_gate 4 223780 223781 223782 220022 220060 617 78 569 2 1295 2 1309 ltac:(lia)
    ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity))|].
  destruct i; [exact (override_gate 5 223799 223800 223801 220062 220101 618 79 570 3 134 3 148 ltac:(lia)
    ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity))|].
  destruct i; [exact (override_gate 6 223819 223820 223822 220103 220142 619 80 571 3 379 3 393 ltac:(lia)
    ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity))|].
  lia.
Qed.
End Circuit.
End RobStall.
