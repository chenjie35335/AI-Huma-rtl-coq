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
Module NpcDeepJalIqGroup.
Import WalkIqFlat.
Definition group := (Cat (Cat (Cat (Cat (Cat (Zero 1)
 (Wire 16 (Tap 160139 32 (Some 0) 504 357)))
 (Cat (Zero 24)
 (Cat (Wire 32 (Tap 160393 32 None 517 159))
 (Wire 32 (Tap 160366 32 None 517 158)))))
 (Cat (Cat (Wire 32 (Tap 160350 32 None 517 157))
 (Cat (Wire 32 (Tap 160333 32 None 517 156))
 (Wire 32 (Tap 160317 32 None 517 155))))
 (Cat (Wire 32 (Tap 160301 32 None 517 154))
 (Cat (Wire 32 (Tap 160286 32 None 517 153))
 (Wire 32 (Tap 160273 32 None 517 152))))))
 (Cat (Cat (Cat (Wire 32 (Tap 160260 32 None 517 151))
 (Wire 2 (Tap 329570 2 None 513 139)))
 (Cat (Wire 2 (Tap 329576 2 None 513 137))
 (Cat (Wire 2 (Tap 329582 2 None 513 135))
 (Wire 2 (Tap 329589 2 None 513 133)))))
 (Cat (Cat (Wire 2 (Tap 329595 2 None 513 131))
 (Cat (Wire 2 (Tap 329600 2 None 513 129))
 (Wire 2 (Tap 329606 2 None 513 127))))
 (Cat (Wire 2 (Tap 329611 2 None 513 125))
 (Cat (Wire 1 (Tap 160210 1 None 483 728))
 (Wire 1 (Tap 160199 1 None 483 727)))))))
 (Cat (Cat (Cat (Cat (Wire 1 (Tap 160188 1 None 483 726))
 (Wire 1 (Tap 160178 1 None 483 725)))
 (Cat (Wire 1 (Tap 160165 1 None 483 724))
 (Cat (Wire 1 (Tap 160154 1 None 483 723))
 (Wire 1 (Tap 160144 1 None 483 722)))))
 (Cat (Cat (Wire 1 (Tap 160133 1 None 483 721))
 (Cat (Wire 1 (Tap 160211 1 None 485 32))
 (Wire 1 (Tap 160200 1 None 485 29))))
 (Cat (Wire 1 (Tap 160190 1 None 485 26))
 (Cat (Wire 1 (Tap 160179 1 None 485 23))
 (Wire 1 (Tap 160166 1 None 485 20))))))
 (Cat (Cat (Cat (Wire 1 (Tap 160156 1 None 485 17))
 (Wire 1 (Tap 160145 1 None 485 14)))
 (Cat (Wire 1 (Tap 160134 1 None 485 11))
 (Cat (Wire 32 (Tap 160217 32 None 504 364))
 (Wire 32 (Tap 160205 32 None 504 363)))))
 (Cat (Cat (Wire 32 (Tap 160194 32 None 504 362))
 (Cat (Wire 32 (Tap 160184 32 None 504 361))
 (Wire 32 (Tap 160173 32 None 504 360))))
 (Cat (Wire 32 (Tap 160160 32 None 504 359))
 (Cat (Wire 32 (Tap 160150 32 None 504 358))
 (Wire 32 (Tap 160139 32 None 504 357)))))))).
Lemma group_valid : valid group.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Definition source st := val st group.
Fixpoint double (n:nat) := match n with O=>group|S m=>Cat (double m) (double m) end.
Lemma many : valid (double 4).
Proof.
  assert (A:valid (double 0)) by exact group_valid.
  assert (B:valid (double 1)) by (split;[exact A|split;[exact A|vm_compute;repeat constructor;discriminate]]).
  assert (C:valid (double 2)) by (split;[exact B|split;[exact B|vm_compute;repeat constructor;discriminate]]).
  assert (D:valid (double 3)) by (split;[exact C|split;[exact C|vm_compute;repeat constructor;discriminate]]).
  split;[exact D|split;[exact D|vm_compute;repeat constructor;discriminate]].
Qed.
End NpcDeepJalIqGroup.
