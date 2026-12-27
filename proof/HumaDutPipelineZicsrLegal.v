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
From Huma Require Import HumaDutCsrPathField.
Module PipelineZicsrLegal.
Import FaultLegal.
Lemma code d st : observed d st -> CsrPathField.kind (word st 209152) ->
 PhysicalGuard.read d st 216342 false.
Proof.
 intros H Op. pose proof (chain _ _ H route wired) as T.
 assert (Hit:existsb (flag st) (keys route)=true).
 { apply existsb_exists.
   assert (Member:forall k,existsb (Z.eqb k) (keys route)=true -> In k (keys route)).
   { intros k W. apply existsb_exists in W as [x [I E]]. apply Z.eqb_eq in E. now subst x. }
   unfold CsrPathField.kind in Op. destruct Op as [O|[O|[O|[O|[O|[O|[]]]]]]].
   - exists 209438. split;[apply Member;vm_compute;reflexivity|].
     rewrite (ReadRoute.bit_value _ _ _ _ (decode_eq _ _ H 209438 198 116 4211 ltac:(vm_compute;reflexivity) ltac:(lia))).
     unfold hit. rewrite LoadHistory.canonical,<-O. reflexivity.
   - exists 209427. split;[apply Member;vm_compute;reflexivity|].
     rewrite (ReadRoute.bit_value _ _ _ _ (decode_eq _ _ H 209427 198 115 8307 ltac:(vm_compute;reflexivity) ltac:(lia))).
     unfold hit. rewrite LoadHistory.canonical,<-O. reflexivity.
   - exists 209426. split;[apply Member;vm_compute;reflexivity|].
     rewrite (ReadRoute.bit_value _ _ _ _ (decode_eq _ _ H 209426 198 114 12403 ltac:(vm_compute;reflexivity) ltac:(lia))).
     unfold hit. rewrite LoadHistory.canonical,<-O. reflexivity.
   - exists 209413. split;[apply Member;vm_compute;reflexivity|].
     rewrite (ReadRoute.bit_value _ _ _ _ (decode_eq _ _ H 209413 198 113 20595 ltac:(vm_compute;reflexivity) ltac:(lia))).
     unfold hit. rewrite LoadHistory.canonical,<-O. reflexivity.
   - exists 209404. split;[apply Member;vm_compute;reflexivity|].
     rewrite (ReadRoute.bit_value _ _ _ _ (decode_eq _ _ H 209404 198 112 24691 ltac:(vm_compute;reflexivity) ltac:(lia))).
     unfold hit. rewrite LoadHistory.canonical,<-O. reflexivity.
   - exists 209402. split;[apply Member;vm_compute;reflexivity|].
     rewrite (ReadRoute.bit_value _ _ _ _ (decode_eq _ _ H 209402 198 111 28787 ltac:(vm_compute;reflexivity) ltac:(lia))).
     unfold hit. rewrite LoadHistory.canonical,<-O. reflexivity.
 }
 rewrite Hit in T. exact T.
Qed.
Lemma clear d st : observed d st -> CsrPathField.kind (word st 209152) ->
 flag st 224016=false -> word st 224069=0.
Proof.
 intros H K V.
 pose proof (code _ _ H K) as R216342.
 pose proof (tap_bit _ _ H 224016 824 15 ltac:(vm_compute;auto)) as R224016. rewrite V in R224016.
 pose proof (FaultGate.right _ _ H 216352 431 490 209125 216342 ltac:(vm_compute;reflexivity) 191 81 ltac:(vm_compute;auto) R216342) as R216352.
 pose proof (FaultGate.right _ _ H 216363 433 654 104581 216352 ltac:(vm_compute;reflexivity) 105 113 ltac:(vm_compute;auto) R216352) as R216363.
 pose proof (FaultGate.drop _ _ H 216371 436 942 208728 216363 ltac:(vm_compute;reflexivity) 160 14 ltac:(vm_compute;auto) R216363) as R216371.
 pose proof (FaultGate.right _ _ H 224027 824 160 209125 224016 ltac:(vm_compute;reflexivity) 191 81 ltac:(vm_compute;auto) R224016) as R224027.
 pose proof (gate_or _ _ H 224041 824 305 216371 224027 false false ltac:(vm_compute;reflexivity) R216371 R224027) as R224041.
 pose proof (FaultGate.right _ _ H 224056 824 450 104581 224041 ltac:(vm_compute;reflexivity) 105 113 ltac:(vm_compute;auto) R224041) as R224056.
 pose proof (FaultGate.drop _ _ H 224069 824 595 208728 224056 ltac:(vm_compute;reflexivity) 160 14 ltac:(vm_compute;auto) R224056) as R224069.
 repeat split.
 - exact (FaultGate.zero _ _ _ R224069).
Qed.
End PipelineZicsrLegal.
