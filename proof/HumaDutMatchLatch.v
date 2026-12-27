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
From Huma Require Import HumaDutMatchDispatch HumaDutStqWrite.
Import MatchDispatch.
Module MatchLatch.
Definition source r := nth (Z.to_nat ((key (f1 r)-235506)/35))
  [273605;273603;273601;273598;273596;273594;273592;273590] 0.
Definition whole r off :=
  Tap (source r) 212 (Some off) 577 (495 + Z.to_nat ((key (f1 r)-235506)/35)).
Definition certified r :=
  Capture.ff 32 (f1 r) (whole r 180) /\
  Capture.ff 6 (f9 r) (whole r 118) /\
  Capture.ff 3 (f10 r) (whole r 115).
Lemma all : Forall certified dispatch.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Definition packet z := (StqWrite.cut z 180 32, StqWrite.cut z 118 6, StqWrite.cut z 115 3).
Theorem latch start env snapshots j r :
  DutTrace.legal start env snapshots (S j) -> In r dispatch ->
  bundle (fst (snapshots (S j))) r = packet (word (fst (snapshots j)) (source r)).
Proof.
  intros L I. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  destruct (proj1 (Forall_forall _ _) all r I) as [A [B C]].
  unfold bundle.
  rewrite (Capture.capture _ _ _ H U _ _ _ A), (Capture.capture _ _ _ H U _ _ _ B),
    (Capture.capture _ _ _ H U _ _ _ C).
  reflexivity.
Qed.
End MatchLatch.
