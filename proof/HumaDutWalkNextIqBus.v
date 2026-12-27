From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWalkNextIqArray.
Import MatchFtqBus WalkIq.
From Huma Require Import HumaDutWalkNextIqFan HumaDutWalkNextIqMask HumaDutWalkNextBareGroup
 HumaDutStqPack HumaDutArbBus HumaDutLoadCore.
Import StqPack WalkIq WalkIqMask.
Module WalkIqBus.
Definition enabled st := LoadLogic.flag st 160395.
Definition write_bus := VExprBinOp VBinBOr
  (VExprBinOp VBinBAnd (node 177173) (ArbBus.expr WalkIqFan.fan))
  (VExprBinOp VBinBAnd (VExprUniOp VUniNeg (node 177173)) (expr array)).
Lemma circuit : row_at cells 804 276 = Some (assignment 177174 7152 write_bus).
Proof. vm_compute. reflexivity. Qed.
Lemma latch : row_at cells 804 364 =
  Some (assignment 329274 7152 (VExprCond (node 160395) (node 177174) (expr array))).
Proof. vm_compute. reflexivity. Qed.
Local Opaque array WalkIqFan.fan.
Definition updated st := Z.lor (Z.land (mask st) (copies (WalkGroup.source st) 4))
  (Z.land (2^7152-1-mask st) (pack st array)).
Definition data st := if enabled st then updated st else pack st array.
Theorem bus d st (H:observed d st) : word st 329274 = data st.
Proof.
  pose proof (contents _ _ H _ registers) as C. rewrite total in C.
  pose proof (good_tap _ _ H 7152 (Tap 177173 7152 None 110 175) ltac:(lia) ltac:(vm_compute;auto)) as M.
  change (good d st 7152 (node 177173) (mask st)) in M.
  pose proof (WalkIqFan.copies _ _ H) as D.
  assert (W:0<7152) by lia.
  pose proof (wiring _ _ H _ _ _ _ _ _ circuit ltac:(lia)
    (set_bits _ _ 7152 W _ _ _ _ (clear_bits _ _ 7152 W _ _ _ _ M D)
      (clear_bits _ _ 7152 W _ _ _ _ (invert _ _ 7152 _ _ M) C))) as B.
  exact (same _ _ _ _ _ (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ latch ltac:(lia)
    (LoadLogic.tap_bit d st H 160395 483 729 ltac:(vm_compute;auto)) B C)).
Qed.
End WalkIqBus.
