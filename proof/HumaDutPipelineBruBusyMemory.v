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
From Huma Require Import HumaDutNpcDeepVector HumaDutPipelineBranch.
Module PipelineBruBusyMemory.
Lemma clear d st : observed d st -> PipelineBranch.supported (word st 209152) ->
word st 213766=0 /\ word st 213686=0 /\ word st 213889=0 /\ word st 213830=0.
Proof.
 intros H K. pose proof (proj1 K) as A. unfold NpcDeepVector.legal in A.
 pose proof (FaultGate.miss _ _ H 209169 198 102 8227 NoWrite.Code ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(change (word st 209152 mod 128 <> 35); lia)) as R209169.
 pose proof (FaultGate.miss _ _ H 209176 198 103 4131 NoWrite.Code ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(change (word st 209152 mod 128 <> 35); lia)) as R209176.
 pose proof (FaultGate.miss _ _ H 209190 198 104 35 NoWrite.Code ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(change (word st 209152 mod 128 <> 35); lia)) as R209190.
 pose proof (FaultGate.miss _ _ H 209193 198 105 20483 NoWrite.Code ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(change (word st 209152 mod 128 <> 3); lia)) as R209193.
 pose proof (FaultGate.miss _ _ H 209204 198 106 16387 NoWrite.Code ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(change (word st 209152 mod 128 <> 3); lia)) as R209204.
 pose proof (FaultGate.miss _ _ H 209215 198 107 8195 NoWrite.Code ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(change (word st 209152 mod 128 <> 3); lia)) as R209215.
 pose proof (FaultGate.miss _ _ H 209216 198 108 4099 NoWrite.Code ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(change (word st 209152 mod 128 <> 3); lia)) as R209216.
 pose proof (FaultGate.miss _ _ H 209231 198 109 3 NoWrite.Code ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(change (word st 209152 mod 128 <> 3); lia)) as R209231.
 pose proof (gate_or _ _ H 209239 217 140 209216 209231 false false ltac:(vm_compute;reflexivity) R209216 R209231) as R209239.
 pose proof (gate_or _ _ H 209240 221 660 209215 209239 false false ltac:(vm_compute;reflexivity) R209215 R209239) as R209240.
 pose proof (gate_or _ _ H 209245 246 94 209204 209240 false false ltac:(vm_compute;reflexivity) R209204 R209240) as R209245.
 pose proof (gate_or _ _ H 209250 247 361 209193 209245 false false ltac:(vm_compute;reflexivity) R209193 R209245) as R209250.
 pose proof (gate_or _ _ H 209263 250 393 209190 209250 false false ltac:(vm_compute;reflexivity) R209190 R209250) as R209263.
 pose proof (gate_or _ _ H 209264 251 340 209176 209263 false false ltac:(vm_compute;reflexivity) R209176 R209263) as R209264.
 pose proof (gate_or _ _ H 209265 266 175 209169 209264 false false ltac:(vm_compute;reflexivity) R209169 R209264) as R209265.
 pose proof (FaultGate.right _ _ H 209278 267 719 209125 209265 ltac:(vm_compute;reflexivity) 191 81 ltac:(vm_compute;auto) R209265) as R209278.
 pose proof (FaultGate.right _ _ H 209287 268 143 104581 209278 ltac:(vm_compute;reflexivity) 105 113 ltac:(vm_compute;auto) R209278) as R209287.
 pose proof (FaultGate.drop _ _ H 209290 268 519 208728 209287 ltac:(vm_compute;reflexivity) 160 14 ltac:(vm_compute;auto) R209287) as R209290.
 pose proof (FaultGate.left _ _ H 213746 829 306 209290 213730 ltac:(vm_compute;reflexivity) 828 897 ltac:(vm_compute;auto) R209290) as R213746.
 pose proof (FaultGate.right _ _ H 213756 829 880 104581 213746 ltac:(vm_compute;reflexivity) 105 113 ltac:(vm_compute;auto) R213746) as R213756.
 pose proof (FaultGate.drop _ _ H 213766 830 389 208728 213756 ltac:(vm_compute;reflexivity) 160 14 ltac:(vm_compute;auto) R213756) as R213766.
 pose proof (FaultGate.left _ _ H 213665 829 305 209290 213650 ltac:(vm_compute;reflexivity) 828 896 ltac:(vm_compute;auto) R209290) as R213665.
 pose proof (FaultGate.right _ _ H 213675 829 879 104581 213665 ltac:(vm_compute;reflexivity) 105 113 ltac:(vm_compute;auto) R213665) as R213675.
 pose proof (FaultGate.drop _ _ H 213686 830 388 208728 213675 ltac:(vm_compute;reflexivity) 160 14 ltac:(vm_compute;auto) R213675) as R213686.
 pose proof (FaultGate.left _ _ H 213870 828 568 209290 213860 ltac:(vm_compute;reflexivity) 828 458 ltac:(vm_compute;auto) R209290) as R213870.
 pose proof (FaultGate.right _ _ H 213881 828 677 104581 213870 ltac:(vm_compute;reflexivity) 105 113 ltac:(vm_compute;auto) R213870) as R213881.
 pose proof (FaultGate.drop _ _ H 213889 828 788 208728 213881 ltac:(vm_compute;reflexivity) 160 14 ltac:(vm_compute;auto) R213881) as R213889.
 pose proof (FaultGate.left _ _ H 213805 828 567 209290 213795 ltac:(vm_compute;reflexivity) 828 457 ltac:(vm_compute;auto) R209290) as R213805.
 pose proof (FaultGate.right _ _ H 213820 828 676 104581 213805 ltac:(vm_compute;reflexivity) 105 113 ltac:(vm_compute;auto) R213805) as R213820.
 pose proof (FaultGate.drop _ _ H 213830 828 787 208728 213820 ltac:(vm_compute;reflexivity) 160 14 ltac:(vm_compute;auto) R213820) as R213830.
 repeat split.
 - exact (FaultGate.zero _ _ _ R213766).
 - exact (FaultGate.zero _ _ _ R213686).
 - exact (FaultGate.zero _ _ _ R213889).
 - exact (FaultGate.zero _ _ _ R213830).
Qed.
End PipelineBruBusyMemory.
