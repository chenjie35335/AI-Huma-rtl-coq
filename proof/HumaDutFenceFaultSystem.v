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
From Huma Require Import HumaDutFaultGate HumaDutFaultLegal.
From Huma Require Import HumaDutStqWrite HumaDutPipelineBranch HumaDutNpcDeepVector HumaDutLoadHistory
 HumaDutNpcDeepRaw HumaDutNpcDeepRob HumaDutSeqDecode.
Module FenceLegal.
Import FaultLegal.
Lemma code d st : observed d st -> LoadHistory.key (word st 209152)=15 \/ LoadHistory.key (word st 209152)=4111 ->
 PhysicalGuard.read d st 216342 false.
Proof.
 intros H Op. pose proof (chain _ _ H route wired) as T.
 assert (Hit:existsb (flag st) (keys route)=true).
 { apply existsb_exists.
   assert (Member:forall k,existsb (Z.eqb k) (keys route)=true -> In k (keys route)).
   { intros k W. apply existsb_exists in W as [x [I E]]. apply Z.eqb_eq in E. now subst x. }
   destruct Op as [O|O].
   - exists 209585. split;[apply Member;vm_compute;reflexivity|].
     rewrite (ReadRoute.bit_value _ _ _ _ (decode_eq _ _ H 209585 198 132 15 ltac:(vm_compute;reflexivity) ltac:(lia))).
     unfold hit. rewrite LoadHistory.canonical,O. reflexivity.
   - exists 209387. split;[apply Member;vm_compute;reflexivity|].
     rewrite (ReadRoute.bit_value _ _ _ _ (decode_eq _ _ H 209387 198 110 4111 ltac:(vm_compute;reflexivity) ltac:(lia))).
     unfold hit. rewrite LoadHistory.canonical,O. reflexivity.
 }
 rewrite Hit in T. exact T.
Qed.
End FenceLegal.
Module FenceFaultSystem.
Lemma clear d st : observed d st -> word st 209152 mod 128<>115 ->
 (LoadHistory.key (word st 209152)=15 \/ LoadHistory.key (word st 209152)=4111) ->
word st 224069=0.
Proof.
 intros H A K.
 pose proof (FenceLegal.code _ _ H K) as R216342.
 pose proof (FaultGate.right _ _ H 216352 431 490 209125 216342 ltac:(vm_compute;reflexivity) 191 81 ltac:(vm_compute;auto) R216342) as R216352.
 pose proof (FaultGate.right _ _ H 216363 433 654 104581 216352 ltac:(vm_compute;reflexivity) 105 113 ltac:(vm_compute;auto) R216352) as R216363.
 pose proof (FaultGate.drop _ _ H 216371 436 942 208728 216363 ltac:(vm_compute;reflexivity) 160 14 ltac:(vm_compute;auto) R216363) as R216371.
 pose proof (FaultGate.miss _ _ H 209402 198 111 28787 NoWrite.Code ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(change (word st 209152 mod 128 <> 115); lia)) as R209402.
 pose proof (FaultGate.miss _ _ H 209404 198 112 24691 NoWrite.Code ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(change (word st 209152 mod 128 <> 115); lia)) as R209404.
 pose proof (FaultGate.miss _ _ H 209413 198 113 20595 NoWrite.Code ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(change (word st 209152 mod 128 <> 115); lia)) as R209413.
 pose proof (FaultGate.miss _ _ H 209426 198 114 12403 NoWrite.Code ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(change (word st 209152 mod 128 <> 115); lia)) as R209426.
 pose proof (FaultGate.miss _ _ H 209427 198 115 8307 NoWrite.Code ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(change (word st 209152 mod 128 <> 115); lia)) as R209427.
 pose proof (FaultGate.miss _ _ H 209438 198 116 4211 NoWrite.Code ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(change (word st 209152 mod 128 <> 115); lia)) as R209438.
 pose proof (FaultGate.miss _ _ H 209449 198 117 301990003 NoWrite.Fence ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(change (word st 209152 mod 128 <> 115); lia)) as R209449.
 pose proof (FaultGate.miss _ _ H 209462 198 118 273678451 NoWrite.Full ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(change (word st 209152 mod 128 <> 115); lia)) as R209462.
 pose proof (FaultGate.miss _ _ H 209471 198 119 2065694835 NoWrite.Full ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(change (word st 209152 mod 128 <> 115); lia)) as R209471.
 pose proof (FaultGate.miss _ _ H 209472 198 120 807403635 NoWrite.Full ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(change (word st 209152 mod 128 <> 115); lia)) as R209472.
 pose proof (FaultGate.miss _ _ H 209487 198 121 270532723 NoWrite.Full ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(change (word st 209152 mod 128 <> 115); lia)) as R209487.
 pose proof (FaultGate.left _ _ H 223514 217 146 209487 73420 ltac:(vm_compute;reflexivity) 94 948 ltac:(vm_compute;auto) R209487) as R223514.
 pose proof (FaultGate.skip _ _ H 223544 246 100 209472 223532 223514 ltac:(vm_compute;reflexivity) 221 666 ltac:(vm_compute;auto) R209472 R223514) as R223544.
 pose proof (gate_or _ _ H 223583 247 366 209471 223544 false false ltac:(vm_compute;reflexivity) R209471 R223544) as R223583.
 pose proof (FaultGate.skip _ _ H 223587 251 344 209462 223569 223583 ltac:(vm_compute;reflexivity) 250 397 ltac:(vm_compute;auto) R209462 R223583) as R223587.
 pose proof (FaultGate.skip _ _ H 223614 267 721 209449 223601 223587 ltac:(vm_compute;reflexivity) 266 179 ltac:(vm_compute;auto) R209449 R223587) as R223614.
 pose proof (FaultGate.skip _ _ H 223662 820 198 209438 223648 223614 ltac:(vm_compute;reflexivity) 820 47 ltac:(vm_compute;auto) R209438 R223614) as R223662.
 pose proof (FaultGate.skip _ _ H 223725 821 148 209427 223711 223662 ltac:(vm_compute;reflexivity) 821 63 ltac:(vm_compute;auto) R209427 R223662) as R223725.
 pose proof (FaultGate.skip _ _ H 223805 821 608 209426 223787 223725 ltac:(vm_compute;reflexivity) 821 498 ltac:(vm_compute;auto) R209426 R223725) as R223805.
 pose proof (FaultGate.skip _ _ H 223863 822 37 209413 223850 223805 ltac:(vm_compute;reflexivity) 821 939 ltac:(vm_compute;auto) R209413 R223805) as R223863.
 pose proof (FaultGate.skip _ _ H 223932 823 198 209404 223919 223863 ltac:(vm_compute;reflexivity) 823 22 ltac:(vm_compute;auto) R209404 R223863) as R223932.
 pose proof (FaultGate.skip _ _ H 224016 824 15 209402 224000 223932 ltac:(vm_compute;reflexivity) 823 902 ltac:(vm_compute;auto) R209402 R223932) as R224016.
 pose proof (FaultGate.right _ _ H 224027 824 160 209125 224016 ltac:(vm_compute;reflexivity) 191 81 ltac:(vm_compute;auto) R224016) as R224027.
 pose proof (gate_or _ _ H 224041 824 305 216371 224027 false false ltac:(vm_compute;reflexivity) R216371 R224027) as R224041.
 pose proof (FaultGate.right _ _ H 224056 824 450 104581 224041 ltac:(vm_compute;reflexivity) 105 113 ltac:(vm_compute;auto) R224041) as R224056.
 pose proof (FaultGate.drop _ _ H 224069 824 595 208728 224056 ltac:(vm_compute;reflexivity) 160 14 ltac:(vm_compute;auto) R224056) as R224069.
 repeat split.
 - exact (FaultGate.zero _ _ _ R224069).
Qed.
End FenceFaultSystem.
