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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutPtwNextEdge.
Import PtwEdge.
From Huma Require Import HumaDutPtwNextLevel HumaDutPtwNextReg.
From Huma Require Import HumaDutPtwNextVpn.
From Huma Require Import HumaDutPtwNextAddress.
Import PtwAddress.
From Huma Require Import HumaDutPtwNextHit.
Import PtwHit.
From Huma Require Import HumaDutPtwNextState.
Import PtwState.
From Huma Require Import HumaDutPtwNextFsm HumaDutPtwNextRoute.
Import PtwFsm PtwRoute PtwVpn.
From Huma Require Import HumaDutPtwNextPacket.
Import PtwPacket.
From Huma Require Import HumaDutPtwNextClient.
Import PtwClient.
From Huma Require Import HumaDutPtwNextSave HumaDutReadTree.
Import PtwSave.
From Huma Require Import HumaDutPtwNextPublish HumaDutPtwNextHistory HumaDutPtwNextPair.
Import PtwPublish PtwHistory PtwPair.
From Huma Require Import HumaDutPtwNextResponse.
Import PtwResponse.
From Huma Require Import HumaDutPtwNextValid HumaDutPtwNextKeep HumaDutPtwNextAligned.
Module PtwDirect.
Definition bypassed st := flag st 177151 && flag st 177152.
Section Logic.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Local Notation B := (PhysicalGuard.read d st).
Local Notation F := (flag st).
Lemma direct : bypassed st=true -> word st 329497=PtwAligned.packet st true.
Proof.
  unfold bypassed. rewrite andb_true_iff. intros [A C].
  pose proof (tap_bit _ _ H 177151 360 599 ltac:(vm_compute;auto)) as X.
  pose proof (tap_bit _ _ H 177152 393 171 ltac:(vm_compute;auto)) as Y. rewrite A in X. rewrite C in Y.
  destruct (LoadLogic.mux d st H 329495 803 630 130 177152 (node 232810) (node 329300) true _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) Y
    (PhysicalPc.get _ _ H 232810 130 846 844 ltac:(vm_compute;auto))
    (PhysicalPc.get _ _ H 329300 130 803 456 ltac:(vm_compute;auto))) as [W Q].
  pose proof (mux_value _ _ H 329496 130 803 740 (node 177151) 329495 381441 _
    ltac:(vm_compute;reflexivity) ltac:(lia) W X Q
    (U 381441 8%nat 845%nat ltac:(vm_compute;reflexivity))) as M.
  destruct (LoadLogic.mux d st H 329497 804 94 130 177151 (node 329496) (RV.lit 130 0) true _ 0
    ltac:(vm_compute;reflexivity) ltac:(lia) X (conj W M) ltac:(split;[lia|reflexivity])) as [_ D].
  change (rd d st 329497 = value 130 (word st 232810)) in D.
  rewrite (proj1 (typed _ _ H 804 94 329497 130 ltac:(vm_compute;auto))) in D.
  unfold word at 1. rewrite D. reflexivity.
Qed.
Lemma miss k p n c x cp cn xp xn :
  row_at cells p n = Some (assignment k 1 (VExprCond (node c) (RV.lit 1 0) (node x))) ->
  located cp cn c 1 -> located xp xn x 1 ->
  F k=true -> F c=false /\ F x=true.
Proof.
  intros T C V. rewrite (ReadRoute.bit_value _ _ _ _ (gate_drop _ _ H _ _ _ _ _ _ _ T
    (tap_bit _ _ H _ _ _ C) (tap_bit _ _ H _ _ _ V))),andb_true_iff,negb_true_iff. auto.
Qed.
Lemma skip k p n c h x m cp cn xp xn :
  row_at cells p n = Some (assignment k 1 (VExprCond (node c) (node h) (node x))) ->
  input_at h 8 m -> located cp cn c 1 -> located xp xn x 1 ->
  F c=false -> F k=true -> F x=true.
Proof.
  intros T W C V R. pose proof (tap_bit _ _ H _ _ _ C) as D. rewrite R in D.
  rewrite (ReadRoute.bit_value _ _ _ _ (pass _ _ H U _ _ _ _ _ _ _ _ _ T W D (tap_bit _ _ H _ _ _ V))). auto.
Qed.
Lemma hit k p n c x cp cn xp xn :
  row_at cells p n = Some (assignment k 1 (VExprBinOp VBinLAnd (node c) (node x))) ->
  located cp cn c 1 -> located xp xn x 1 ->
  F k=true -> F c=true /\ F x=true.
Proof.
  intros T C V. rewrite (ReadRoute.bit_value _ _ _ _ (land _ _ H _ _ _ _ _ _ _ T
    (tap_bit _ _ H _ _ _ C) (tap_bit _ _ H _ _ _ V))),andb_true_iff. auto.
Qed.
Lemma valid_request : F 160006=true -> F 271565=true.
Proof.
  intro A0.  destruct (hit 160006 156 334 159372 330098 133 604 124 448 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A0) as [A1 _].
  destruct (hit 159372 133 604 159368 158743 131 191 14 108 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A1) as [A2 _].
  destruct (hit 159368 131 191 159367 159365 105 670 129 887 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A2) as [A3 _].
  destruct (hit 159367 105 670 159339 159366 96 185 14 327 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A3) as [A4 _].
  destruct (hit 159339 96 185 159337 159338 58 127 14 313 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A4) as [A5 _].
  destruct (hit 159337 58 127 159336 271565 14 312 874 313 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A5) as [_ V]. exact V.
Qed.
End Logic.
End PtwDirect.
