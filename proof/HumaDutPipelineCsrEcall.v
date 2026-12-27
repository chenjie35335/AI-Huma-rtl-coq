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
From Huma Require Import HumaDutCsrPathField HumaDutLoadHistory HumaDutFenceNextDenied HumaDutFenceNextDecode HumaDutFenceNextFetch.
Module PipelineCsrEcall.
Lemma non_system x : CsrPathField.kind x -> LoadHistory.key x<>115.
Proof.
 unfold CsrPathField.kind. intros [K|[K|[K|[K|[K|[K|[]]]]]]] E;rewrite E in K;discriminate.
Qed.
Lemma full_miss d st (H:observed d st) (K:CsrPathField.kind (word st 209152)) k p n c :
 row_at cells p n = Some (eqn k (test (RV.lit 32 c) (node 209152))) ->
 0<=c<2^32 -> LoadHistory.key c=115 -> PhysicalGuard.read d st k false.
Proof.
 intros L W F. apply (compute _ _ H _ _ _ _ _ _ L).
 destruct (PhysicalPc.get d st H 209152 32 197 62 ltac:(vm_compute;auto)) as [C D].
 unfold test,ev,RV.resize,RV.cast,node. cbn [evalExpr sfbits]. unfold rd in D. rewrite D.
 change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z ((c mod 2^32) =? (word st 209152 mod 2^32))))) = value 1 0).
 rewrite (Z.mod_small c _ W),(Z.mod_small _ _ C).
 destruct (Z.eqb_spec c (word st 209152)) as [E|E];[subst c;exfalso;exact (non_system _ K F)|reflexivity].
Qed.
Lemma clear d st : observed d st -> CsrPathField.kind (word st 209152) ->
word st 214139=0 /\ word st 214080=0 /\ word st 214000=0 /\ word st 224209=0 /\ PhysicalGuard.read d st 223614 false.
Proof.
 intros H K.
 pose proof (full_miss _ _ H K 209569 198 131 115 ltac:(vm_compute;reflexivity) ltac:(lia) eq_refl) as R209569.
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
 pose proof (full_miss _ _ H K 209564 198 130 1048691 ltac:(vm_compute;reflexivity) ltac:(lia) eq_refl) as R209564.
 pose proof (FaultGate.right _ _ H 224181 217 147 209125 209564 ltac:(vm_compute;reflexivity) 191 81 ltac:(vm_compute;auto) R209564) as R224181.
 pose proof (FaultGate.right _ _ H 224197 221 667 104581 224181 ltac:(vm_compute;reflexivity) 105 113 ltac:(vm_compute;auto) R224181) as R224197.
 pose proof (FaultGate.drop _ _ H 224209 246 101 208728 224197 ltac:(vm_compute;reflexivity) 160 14 ltac:(vm_compute;auto) R224197) as R224209.
 pose proof (FenceDecode.sf_equal d st H) as R209449.
 unfold FenceDecode.sf_hit in R209449. rewrite FenceFetch.canonical in R209449.
 assert (No: 301990003 <> FenceFetch.sf_key (word st 209152)).
 { intro E. exact (non_system _ K (FenceDenied.lower _ (eq_sym E))). }
 rewrite (proj2 (Z.eqb_neq _ _) No) in R209449.
 pose proof (full_miss _ _ H K 209462 198 118 273678451 ltac:(vm_compute;reflexivity) ltac:(lia) eq_refl) as R209462.
 pose proof (full_miss _ _ H K 209471 198 119 2065694835 ltac:(vm_compute;reflexivity) ltac:(lia) eq_refl) as R209471.
 pose proof (full_miss _ _ H K 209472 198 120 807403635 ltac:(vm_compute;reflexivity) ltac:(lia) eq_refl) as R209472.
 pose proof (full_miss _ _ H K 209487 198 121 270532723 ltac:(vm_compute;reflexivity) ltac:(lia) eq_refl) as R209487.
 pose proof (FaultGate.left _ _ H 223514 217 146 209487 73420 ltac:(vm_compute;reflexivity) 94 948 ltac:(vm_compute;auto) R209487) as R223514.
 pose proof (FaultGate.skip _ _ H 223544 246 100 209472 223532 223514 ltac:(vm_compute;reflexivity) 221 666 ltac:(vm_compute;auto) R209472 R223514) as R223544.
 pose proof (gate_or _ _ H 223583 247 366 209471 223544 false false ltac:(vm_compute;reflexivity) R209471 R223544) as R223583.
 pose proof (FaultGate.skip _ _ H 223587 251 344 209462 223569 223583 ltac:(vm_compute;reflexivity) 250 397 ltac:(vm_compute;auto) R209462 R223583) as R223587.
 pose proof (FaultGate.skip _ _ H 223614 267 721 209449 223601 223587 ltac:(vm_compute;reflexivity) 266 179 ltac:(vm_compute;auto) R209449 R223587) as R223614.
 repeat split.
 - exact (FaultGate.zero _ _ _ R214139).
 - exact (FaultGate.zero _ _ _ R214080).
 - exact (FaultGate.zero _ _ _ R214000).
 - exact (FaultGate.zero _ _ _ R224209).
 - exact R223614.
Qed.
End PipelineCsrEcall.
