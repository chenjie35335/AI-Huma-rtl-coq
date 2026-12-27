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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
Import LoadLogic.
From Huma Require Import HumaDutNpcFault.
From Huma Require Import HumaDutReadRoute HumaDutLdStep HumaDutNoWrite HumaDutRdLookup
 HumaDutGprPositiveLookup HumaDutLdClass HumaDutNpcFetch.
From Huma Require Import HumaDutFaultGate.
Module FenceFaultBranch.
Lemma clear d st : observed d st -> word st 209152 mod 128<>103 /\ word st 209152 mod 128<>111 /\ word st 209152 mod 128<>99 ->
word st 215646=0.
Proof.
 intros H K. rename K into A.
 pose proof (FaultGate.miss _ _ H 209744 198 152 28771 NoWrite.Code ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(change (word st 209152 mod 128 <> 99); lia)) as R209744.
 pose proof (FaultGate.miss _ _ H 209749 198 153 24675 NoWrite.Code ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(change (word st 209152 mod 128 <> 99); lia)) as R209749.
 pose proof (FaultGate.miss _ _ H 209754 198 154 20579 NoWrite.Code ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(change (word st 209152 mod 128 <> 99); lia)) as R209754.
 pose proof (FaultGate.miss _ _ H 209769 198 155 16483 NoWrite.Code ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(change (word st 209152 mod 128 <> 99); lia)) as R209769.
 pose proof (FaultGate.miss _ _ H 209772 198 156 4195 NoWrite.Code ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(change (word st 209152 mod 128 <> 99); lia)) as R209772.
 pose proof (FaultGate.miss _ _ H 209777 198 157 99 NoWrite.Code ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(change (word st 209152 mod 128 <> 99); lia)) as R209777.
 pose proof (FaultGate.miss _ _ H 209793 198 158 103 NoWrite.Code ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(change (word st 209152 mod 128 <> 103); lia)) as R209793.
 pose proof (FaultGate.miss _ _ H 211242 198 159 111 NoWrite.Short ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(change (word st 209152 mod 128 <> 111); lia)) as R211242.
 pose proof (FaultGate.left _ _ H 215385 483 66 211242 215370 ltac:(vm_compute;reflexivity) 481 924 ltac:(vm_compute;auto) R211242) as R215385.
 pose proof (FaultGate.skip _ _ H 215406 827 185 209793 215395 215385 ltac:(vm_compute;reflexivity) 827 41 ltac:(vm_compute;auto) R209793 R215385) as R215406.
 pose proof (FaultGate.skip _ _ H 215439 827 569 209777 215429 215406 ltac:(vm_compute;reflexivity) 827 464 ltac:(vm_compute;auto) R209777 R215406) as R215439.
 pose proof (FaultGate.skip _ _ H 215474 827 879 209772 215464 215439 ltac:(vm_compute;reflexivity) 827 776 ltac:(vm_compute;auto) R209772 R215439) as R215474.
 pose proof (FaultGate.skip _ _ H 215508 828 150 209769 215493 215474 ltac:(vm_compute;reflexivity) 828 46 ltac:(vm_compute;auto) R209769 R215474) as R215508.
 pose proof (FaultGate.skip _ _ H 215544 828 462 209754 215529 215508 ltac:(vm_compute;reflexivity) 828 357 ltac:(vm_compute;auto) R209754 R215508) as R215544.
 pose proof (FaultGate.skip _ _ H 215574 828 792 209749 215565 215544 ltac:(vm_compute;reflexivity) 828 681 ltac:(vm_compute;auto) R209749 R215544) as R215574.
 pose proof (FaultGate.skip _ _ H 215609 829 884 209744 215599 215574 ltac:(vm_compute;reflexivity) 829 310 ltac:(vm_compute;auto) R209744 R215574) as R215609.
 pose proof (FaultGate.right _ _ H 215624 830 393 209125 215609 ltac:(vm_compute;reflexivity) 191 81 ltac:(vm_compute;auto) R215609) as R215624.
 pose proof (FaultGate.right _ _ H 215635 830 873 104581 215624 ltac:(vm_compute;reflexivity) 105 113 ltac:(vm_compute;auto) R215624) as R215635.
 pose proof (FaultGate.drop _ _ H 215646 831 154 208728 215635 ltac:(vm_compute;reflexivity) 160 14 ltac:(vm_compute;auto) R215635) as R215646.
 repeat split.
 - exact (FaultGate.zero _ _ _ R215646).
Qed.
End FenceFaultBranch.
