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
From Huma Require Import HumaDutTrapLogic.
From Huma Require Import HumaDutTrapLogic HumaDutTrapPriority HumaDutCapture
  HumaDutFenceBank HumaDutFence HumaDutEdge HumaDutPriority.
From Huma Require Import HumaDutFenceNextControl HumaDutWbBase HumaDutInput.
From Huma Require Import HumaDutFenceNextOrder HumaDutFenceNextDecode.
Module FenceRefine.
Import RobFlags LoadDecode.
Definition commit old i k := i = 0%nat /\ kind old i = k /\ flag old 89897 = false.
Definition alignment old st i :=
  accepted st = true -> flag st 104581 = true ->
  (hit st 15 = true -> commit old i 8) /\
  (hit st 4111 = true -> commit old i 13) /\
  (FenceDecode.sf_hit st = true -> flag st 74394 = true -> commit old i 12).
Lemma head old i k :
  EdgeRetire.rob_valid old i = 1 -> commit old i k ->
  i=0%nat /\ FenceControl.normal old /\ kind old 0 = k.
Proof. intros V [-> [K X]]. exact (conj eq_refl (conj (conj V X) K)). Qed.

Theorem contract start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) old i ->
  alignment old st i -> FenceTrace.contract st i.
Proof.
  intros L old st i [_ [_ R]] A.
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
  split;[|split]; intro T.
  - destruct (FenceDecode.order d st H T) as [B [C X]].
    destruct (head old i 8 R (proj1 (A B C) X)) as [Z [N K]].
    exact (FenceOrder.order _ _ _ _ L Z N K).
  - destruct (FenceDecode.fencei d st H T) as [B [C X]].
    destruct (head old i 13 R (proj1 (proj2 (A B C)) X)) as [_ [N K]].
    exact (proj1 (FenceControl.broadcast _ _ _ _ i L I N) K).
  - destruct (FenceDecode.sfence d st H T) as [B [C [X Y]]].
    destruct (head old i 12 R (proj2 (proj2 (A B C)) X Y)) as [_ [N K]].
    exact (proj2 (FenceControl.broadcast _ _ _ _ i L I N) K).
Qed.
End FenceRefine.
