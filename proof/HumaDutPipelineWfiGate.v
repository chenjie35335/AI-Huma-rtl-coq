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
From Huma Require Import HumaDutFenceNextSlot HumaDutIrqFront HumaDutIrqExact
 HumaDutLoadHistory HumaDutReadTree HumaDutLoadFetch HumaDutFetchLine HumaDutModeTrace.
From Huma Require HumaStoreChecker.
Module PipelineWfiGate.
Import RobFlags LoadDecode.
Definition denied priv status := ((priv <? 3) && (bitSlice status 21 22 =? 1)) || (priv =? 0).
Lemma tw d st : observed d st ->
 PhysicalGuard.read d st 223471 (denied (word st 232776) (word st 232778)).
Proof.
  intro H. destruct (PhysicalPc.get _ _ H 232776 2 846 810 ltac:(vm_compute;auto)) as [N X].
  change (0<=word st 232776<4) in N. unfold rd in X.
  assert (R : word st 232776=0 \/ word st 232776=1 \/ word st 232776=2 \/ word st 232776=3) by lia.
  assert (S : PhysicalGuard.read d st 208516 (word st 232776 <? 3)).
  { apply (compute _ _ H 208516 1 11 66 (VExprBinOp VBinLt (node 232776) (RV.lit 2 3)) _ ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. rewrite X.
    destruct R as [-> | [-> | [-> | ->]]];reflexivity. }
  assert (U : PhysicalGuard.read d st 213928 (word st 232776 =? 0)).
  { apply (compute _ _ H 213928 1 11 69 (VExprUniOp VUniNot (node 232776))
      _ ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. rewrite X.
    destruct R as [-> | [-> | [-> | ->]]];reflexivity. }
  pose proof (RobFlags.bit_at _ _ H (Tap 232778 32 (Some 21) 846 812)
    ltac:(vm_compute;repeat constructor;discriminate)) as T.
  pose proof (TrapLogic.band _ _ H 223465 42 278 (node 208516)
    (tap_expr 1 (Tap 232778 32 (Some 21) 846 812)) _ _ ltac:(vm_compute;reflexivity) S T) as B.
  exact (gate_or _ _ H 223471 94 945 223465 213928 _ _
    ltac:(vm_compute;reflexivity) B U).
Qed.
End PipelineWfiGate.
