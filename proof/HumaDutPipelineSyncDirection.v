From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots.
Import Frame Bus.
From Huma Require Import HumaDutPriority HumaDutEdge.

From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutStqFastTypeQNoA.

From Huma Require Import HumaDutPipelineSyncOpcode HumaDutPipelineSyncFetch HumaDutPipelineTrapStepRecords
 HumaDutStqProtocol HumaDutCsrIrq HumaDutPipelineAccess HumaDutPipelineSv32Store HumaDutPipelineSv32Load.
From Huma Require Import HumaDutWbRobGeneration HumaDutPipelineSyncClass HumaDutPipelineSyncDrive
 HumaDutPipelineTrapStepPulse HumaDutPipelineSyncSideRob HumaDutRobDonePhysical HumaDutStqFastTypeQOrigin.
Module PipelineSyncDirection.
Theorem port init env s j k b n t m:
 DutTrace.legal init env s (S j) ->
 Priority.event (env j) (env(S j)) (fst(s j)) (Slots.slot (env(S j))) ->
 StqFastTypeQNoA.rv32im s j ->
 CsrIrq.synchronous (fst(s j))=true -> PipelineTrapStepRecords.page s j ->
 n=RobPhysical.index (fst(s j)) (Slots.slot (env(S j))) ->
 WbRobGeneration.origin env s j n t m -> (S t<k<j)%nat ->
 (6<=b<13)%nat -> PipelineSyncDrive.fires (fst(s k)) n b ->
 ((b<10)%nat <-> word (fst(s j)) 89888=32).
Proof.
 intros L E N Y Pg Eq O K I F.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as A.
 unfold PipelineSyncDrive.fires in F.
 destruct (Nat.ltb_spec b 10) as [T|T].
 - split;[intros _|auto]. destruct Pg as [G|G];[|exact G].
   pose proof (PipelineSyncClass.load_result _ _ _ j k n t m b P A O K ltac:(lia) F) as W.
   pose proof (PipelineSyncOpcode.faults _ _ _ _ _ _ _ false P A O ltac:(cbv iota;lia)) as H.
   rewrite Eq,(PipelineTrapStepPulse.first _ _ _ _ L E Y) in H.
   exact (False_rect _ (PipelineSyncSideRob.excluded false _ _ _ _ P ltac:(lia) H G)).
 - split;[lia|intro G].
   pose proof (PipelineSyncClass.store_result _ _ _ j k n t m (b-10)%nat P A O K ltac:(lia) F) as W.
   pose proof (PipelineSyncOpcode.faults _ _ _ _ _ _ _ true P A O ltac:(cbv iota;lia)) as H.
   rewrite Eq,(PipelineTrapStepPulse.first _ _ _ _ L E Y) in H.
   exact (False_rect _ (PipelineSyncSideRob.excluded true _ _ _ _ P ltac:(lia) H G)).
Qed.
End PipelineSyncDirection.
