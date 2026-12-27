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

From Huma Require Import HumaDutReadBank.
From Huma Require Import HumaDutFtqPcLine.
Module FtqPcRows7.
Import Bus ReadBank FtqPcLine.
Definition g14 := group 255720 255728 255736 255744 .
Lemma checked14 : ready g14.
Proof. unfold ready,block. repeat match goal with |- _ /\ _ => split | |- Forall _ _ => apply taps_all end;
  vm_compute;repeat constructor;discriminate. Qed.
Definition g15 := group 255760 255768 255776 255784 .
Lemma checked15 : ready g15.
Proof. unfold ready,block. repeat match goal with |- _ /\ _ => split | |- Forall _ _ => apply taps_all end;
  vm_compute;repeat constructor;discriminate. Qed.
End FtqPcRows7.
