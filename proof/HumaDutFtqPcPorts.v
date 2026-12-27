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
From Huma Require Import HumaDutFtqPcBank HumaDutFtqPcIndex.
Import FtqPcBank FtqPcIndex.
Module FtqPcPorts.
Definition trap_line := Port (L 130163 218 367) (L 130171 222 272) (L 130072 222 270)
  (L 130078 247 159) (L 130084 250 237) 362756 452.
Definition trap_pc := Port (L 130049 218 366) (L 130093 222 269) (L 130096 251 85)
  (L 130100 266 48) (L 130106 267 631) 362758 454.
Definition slot_line := Port (L 130326 218 369) (L 130333 222 277) (L 130225 222 274)
  (L 130235 247 161) (L 130244 250 239) 362762 458.
Definition slot_pc := Port (L 130197 218 368) (L 130248 222 273) (L 130249 251 87)
  (L 130252 266 50) (L 130260 267 632) 362764 460.
Lemma trap : wired 6 256 vector trap_line /\ wired 3 32 (op (result trap_line)) trap_pc.
Proof. vm_compute;repeat split. Qed.
Lemma slot : wired 6 256 vector slot_line /\ wired 3 32 (op (result slot_line)) slot_pc.
Proof. vm_compute;repeat split. Qed.
End FtqPcPorts.
