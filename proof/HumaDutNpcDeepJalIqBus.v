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
From Huma Require Import HumaDutNpcDeepJalIqRead HumaDutNpcDeepJalIqMask HumaDutNpcDeepJalIqGroup HumaDutNpcDeepJalIqFan.
Import NpcDeepJalIqMask NpcDeepJalIqGroup NpcDeepJalIqFan NpcDeepJalIqRead.
Module NpcDeepJalIqBus.
Definition enabled st := LoadLogic.flag st 160395.
Definition write_bus := VExprBinOp VBinBOr
  (VExprBinOp VBinBAnd (node 160414) (ArbBus.expr NpcDeepJalIqFan.fan))
  (VExprBinOp VBinBAnd (VExprUniOp VUniNeg (node 160414)) (expr array)).
Lemma circuit : row_at cells 519 0 = Some (assignment 160415 9872 write_bus).
Proof. vm_compute. reflexivity. Qed.
Lemma latch : row_at cells 521 130 =
  Some (assignment 329506 9872 (VExprCond (node 160395) (node 160415) (expr array))).
Proof. vm_compute. reflexivity. Qed.
Local Opaque array NpcDeepJalIqFan.fan.
Definition updated st := Z.lor (Z.land (mask st) (repeat_bus (source st) 4))
  (Z.land (2^9872-1-mask st) (val st array)).
Definition data st := if enabled st then updated st else val st array.
Theorem bus d st (H:observed d st) : word st 329506 = data st.
Proof.
  pose proof (ArbBus.evaluate _ _ _ H registers) as C. rewrite total in C.
  pose proof (good_tap _ _ H 9872 (Tap 160414 9872 None 110 174) ltac:(lia) ltac:(vm_compute;auto)) as M.
  change (good d st 9872 (node 160414) (mask st)) in M.
  pose proof (NpcDeepJalIqFan.copies _ _ H) as D.
  assert (W:0<9872) by lia.
  pose proof (wiring _ _ H _ _ _ _ _ _ circuit ltac:(lia)
    (set_bits _ _ 9872 W _ _ _ _ (clear_bits _ _ 9872 W _ _ _ _ M D)
      (clear_bits _ _ 9872 W _ _ _ _ (invert _ _ 9872 _ _ M) C))) as B.
  exact (same _ _ _ _ _ (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ latch ltac:(lia)
    (LoadLogic.tap_bit d st H 160395 483 729 ltac:(vm_compute;auto)) B C)).
Qed.
End NpcDeepJalIqBus.
