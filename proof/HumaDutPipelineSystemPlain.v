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
From Huma Require Import HumaDutFaultLegal HumaDutFenceFaultArithmetic HumaDutFenceFaultSystem
 HumaDutFenceFaultMemory HumaDutFenceFaultBranch HumaDutFenceFaultEcall HumaDutPipelineFenceDecode
 HumaDutFaultVector HumaDutFaultFetch HumaDutLoadDecode HumaDutLoadFetch HumaDutSequential
 HumaDutCsrIrq HumaDutFence HumaDutModeNextLegal.
From Huma Require Import HumaDutSeqDecode HumaDutPipelineWfiGate.
Module PipelineSystemPlain.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B:=(PhysicalGuard.read d st).
Definition plain:=word st 209152 mod 128<>115 \/ word st 209152=115 \/ word st 209152=1048691.
Hypothesis K:plain.
Lemma full k n c: row_at cells 198 n=Some (eqn k (test (RV.lit 32 c) (node 209152))) ->
 0<=c<2^32 -> c mod 128=115 -> c<>115 -> c<>1048691 -> B k false.
Proof.
 intros L W C X Y. destruct K as [A|A].
 - exact (FaultGate.miss _ _ H k 198 n c NoWrite.Full L W ltac:(now rewrite C)).
 - destruct (PhysicalPc.get _ _ H 209152 32 197 62 ltac:(vm_compute;auto)) as [D R].
   pose proof (SeqDecode.match32 _ _ H k 198 n c (node 209152) _ L R W D) as U.
   now rewrite (proj2 (Z.eqb_neq c (word st 209152)) ltac:(destruct A;congruence)) in U.
Qed.
Lemma code k n c: row_at cells 198 n=Some (eqn k (test (RV.lit 32 c) (NoWrite.expr NoWrite.Code))) ->
 0<=c<2^32 -> c mod 128=115 -> c<>115 -> B k false.
Proof.
 intros L W C X. destruct K as [A|A].
 - exact (FaultGate.miss _ _ H k 198 n c NoWrite.Code L W ltac:(now rewrite C)).
 - pose proof (decode_eq _ _ H k 198 n c L W) as Y.
   assert (V:LoadLogic.decode st mod 2^32=115) by (rewrite LoadHistory.canonical; destruct A as [->| ->];reflexivity).
   unfold hit in Y. now rewrite V,(proj2 (Z.eqb_neq _ _) X) in Y.
Qed.
Lemma sf:B 209449 false.
Proof.
 destruct K as [A|A].
 - exact (FaultGate.miss _ _ H 209449 198 117 301990003 NoWrite.Fence ltac:(vm_compute;reflexivity) ltac:(lia) A).
 - pose proof (FenceDecode.sf_equal d st H) as U. unfold FenceDecode.sf_hit in U.
   rewrite FenceFetch.canonical in U. destruct A as [Y|Y];rewrite Y in U;exact U.
Qed.
Lemma clear:flag st 224016=false.
Proof.
 pose proof (code 209402 111 28787 ltac:(vm_compute;reflexivity) ltac:(lia) eq_refl ltac:(discriminate)) as R209402.
 pose proof (code 209404 112 24691 ltac:(vm_compute;reflexivity) ltac:(lia) eq_refl ltac:(discriminate)) as R209404.
 pose proof (code 209413 113 20595 ltac:(vm_compute;reflexivity) ltac:(lia) eq_refl ltac:(discriminate)) as R209413.
 pose proof (code 209426 114 12403 ltac:(vm_compute;reflexivity) ltac:(lia) eq_refl ltac:(discriminate)) as R209426.
 pose proof (code 209427 115 8307 ltac:(vm_compute;reflexivity) ltac:(lia) eq_refl ltac:(discriminate)) as R209427.
 pose proof (code 209438 116 4211 ltac:(vm_compute;reflexivity) ltac:(lia) eq_refl ltac:(discriminate)) as R209438.
 pose proof sf as R209449.
 pose proof (full 209462 118 273678451 ltac:(vm_compute;reflexivity) ltac:(lia) eq_refl ltac:(discriminate) ltac:(discriminate)) as R209462.
 pose proof (full 209471 119 2065694835 ltac:(vm_compute;reflexivity) ltac:(lia) eq_refl ltac:(discriminate) ltac:(discriminate)) as R209471.
 pose proof (full 209472 120 807403635 ltac:(vm_compute;reflexivity) ltac:(lia) eq_refl ltac:(discriminate) ltac:(discriminate)) as R209472.
 pose proof (full 209487 121 270532723 ltac:(vm_compute;reflexivity) ltac:(lia) eq_refl ltac:(discriminate) ltac:(discriminate)) as R209487.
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
 exact (ReadRoute.bit_value _ _ _ _ R224016).
Qed.
End Circuit.
Theorem other d st:observed d st -> word st 209152 mod 128<>115 -> flag st 224016=false.
Proof. intros H A. exact (clear _ _ H (or_introl A)). Qed.
Theorem system d st:observed d st -> (word st 209152=115 \/ word st 209152=1048691) -> flag st 224016=false.
Proof. intros H A. exact (clear _ _ H (or_intror A)). Qed.
End PipelineSystemPlain.
