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
From Huma Require Import HumaDutWalkNextIqMask HumaDutStqPack.
From Huma Require Import HumaDutWalkNextIqRead HumaDutArbBus HumaDutLoadCore HumaDutStqWrite HumaDutWalkNextIqFlat.
Import ArbBus LoadLogic.
From Huma Require Import HumaDutNpcDeepJalPtabRead HumaDutNpcDeepJalPtabMask HumaDutNpcDeepJalPtabGroup HumaDutNpcDeepJalPtabFan.
Import NpcDeepJalPtabMask NpcDeepJalPtabGroup NpcDeepJalPtabFan NpcDeepJalPtabRead.
Module NpcDeepJalPtabBus.
Definition enabled st := LoadLogic.flag st 158766.
Definition write_bus := VExprBinOp VBinBOr
  (VExprBinOp VBinBAnd (node 172963) (ArbBus.expr NpcDeepJalPtabFan.fan))
  (VExprBinOp VBinBAnd (VExprUniOp VUniNeg (node 172963)) (expr array)).
Lemma circuit : row_at cells 310 115 = Some (assignment 172965 13536 write_bus).
Proof. vm_compute. reflexivity. Qed.
Lemma latch : row_at cells 318 859 =
  Some (assignment 277505 13536 (VExprCond (node 158766) (node 172965) (expr array))).
Proof. vm_compute. reflexivity. Qed.
Local Opaque array NpcDeepJalPtabFan.fan.
Definition updated st := Z.lor (Z.land (mask st) (repeat_bus (source st) 4))
  (Z.land (2^13536-1-mask st) (val st array)).
Definition data st := if enabled st then updated st else val st array.
Theorem bus d st (H:observed d st) : word st 277505 = data st.
Proof.
  pose proof (ArbBus.evaluate _ _ _ H registers) as C. rewrite total in C.
  pose proof (good_tap _ _ H 13536 (Tap 172963 13536 None 110 468) ltac:(lia) ltac:(vm_compute;auto)) as M.
  change (good d st 13536 (node 172963) (mask st)) in M.
  pose proof (NpcDeepJalPtabFan.copies _ _ H) as D.
  assert (W:0<13536) by lia.
  pose proof (wiring _ _ H _ _ _ _ _ _ circuit ltac:(lia)
    (set_bits _ _ 13536 W _ _ _ _ (clear_bits _ _ 13536 W _ _ _ _ M D)
      (clear_bits _ _ 13536 W _ _ _ _ (invert _ _ 13536 _ _ M) C))) as B.
  exact (same _ _ _ _ _ (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ latch ltac:(lia)
    (LoadLogic.tap_bit d st H 158766 105 632 ltac:(vm_compute;auto)) B C)).
Qed.
End NpcDeepJalPtabBus.
