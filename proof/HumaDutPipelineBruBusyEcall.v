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
Module PipelineBruBusyEcall.
Lemma clear d st : observed d st -> PipelineBranch.supported (word st 209152) ->
word st 214139=0 /\ word st 214080=0 /\ word st 214000=0 /\ word st 224209=0.
Proof.
 intros H K. pose proof (proj1 K) as A. unfold NpcDeepVector.legal in A.
 pose proof (FaultGate.miss _ _ H 209569 198 131 115 NoWrite.Full ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(change (word st 209152 mod 128 <> 115); lia)) as R209569.
 pose proof (FaultGate.left _ _ H 214103 217 150 209569 214023 ltac:(vm_compute;reflexivity) 11 70 ltac:(vm_compute;auto) R209569) as R214103.
 pose proof (FaultGate.right _ _ H 214113 221 670 209125 214103 ltac:(vm_compute;reflexivity) 191 81 ltac:(vm_compute;auto) R214103) as R214113.
 pose proof (FaultGate.right _ _ H 214123 246 104 104581 214113 ltac:(vm_compute;reflexivity) 105 113 ltac:(vm_compute;auto) R214113) as R214123.
 pose proof (FaultGate.drop _ _ H 214139 247 369 208728 214123 ltac:(vm_compute;reflexivity) 160 14 ltac:(vm_compute;auto) R214123) as R214139.
 pose proof (FaultGate.left _ _ H 214044 217 149 209569 214034 ltac:(vm_compute;reflexivity) 42 286 ltac:(vm_compute;auto) R209569) as R214044.
 pose proof (FaultGate.right _ _ H 214059 221 669 209125 214044 ltac:(vm_compute;reflexivity) 191 81 ltac:(vm_compute;auto) R214044) as R214059.
 pose proof (FaultGate.right _ _ H 214069 246 103 104581 214059 ltac:(vm_compute;reflexivity) 105 113 ltac:(vm_compute;auto) R214059) as R214069.
 pose proof (FaultGate.drop _ _ H 214080 247 368 208728 214069 ltac:(vm_compute;reflexivity) 160 14 ltac:(vm_compute;auto) R214069) as R214080.
 pose proof (FaultGate.left _ _ H 213964 217 148 209569 213953 ltac:(vm_compute;reflexivity) 94 949 ltac:(vm_compute;auto) R209569) as R213964.
 pose proof (FaultGate.right _ _ H 213979 221 668 209125 213964 ltac:(vm_compute;reflexivity) 191 81 ltac:(vm_compute;auto) R213964) as R213979.
 pose proof (FaultGate.right _ _ H 213989 246 102 104581 213979 ltac:(vm_compute;reflexivity) 105 113 ltac:(vm_compute;auto) R213979) as R213989.
 pose proof (FaultGate.drop _ _ H 214000 247 367 208728 213989 ltac:(vm_compute;reflexivity) 160 14 ltac:(vm_compute;auto) R213989) as R214000.
 pose proof (FaultGate.miss _ _ H 209564 198 130 1048691 NoWrite.Full ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(change (word st 209152 mod 128 <> 115); lia)) as R209564.
 pose proof (FaultGate.right _ _ H 224181 217 147 209125 209564 ltac:(vm_compute;reflexivity) 191 81 ltac:(vm_compute;auto) R209564) as R224181.
 pose proof (FaultGate.right _ _ H 224197 221 667 104581 224181 ltac:(vm_compute;reflexivity) 105 113 ltac:(vm_compute;auto) R224181) as R224197.
 pose proof (FaultGate.drop _ _ H 224209 246 101 208728 224197 ltac:(vm_compute;reflexivity) 160 14 ltac:(vm_compute;auto) R224197) as R224209.
 repeat split.
 - exact (FaultGate.zero _ _ _ R214139).
 - exact (FaultGate.zero _ _ _ R214080).
 - exact (FaultGate.zero _ _ _ R214000).
 - exact (FaultGate.zero _ _ _ R224209).
Qed.
End PipelineBruBusyEcall.
