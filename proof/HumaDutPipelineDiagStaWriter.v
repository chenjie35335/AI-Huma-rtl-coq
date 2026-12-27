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
From Huma Require Import HumaDutEdge HumaDutFrame HumaDutFrontRetired HumaDutLoadCore HumaDutNpcDeepLdBrLive HumaDutNpcDeepLdIqActiveAge HumaDutNpcDeepLdIqMemory HumaDutNpcDeepLdIqNoSc HumaDutNpcDeepLdIqRelease HumaDutNpcDeepLdIqReturn HumaDutNpcDeepLdIqUnique HumaDutNpcDeepLdWindow HumaDutNpcDeepLoadTlbClass HumaDutNpcDeepPartSource HumaDutNpcDeepTagUnited HumaDutPipelineCoverage HumaDutPipelineJoint HumaDutPipelineLoadPfPort HumaDutPipelineSyncDrive HumaDutPipelineSyncOpcode HumaDutSqWbd HumaDutStq HumaDutStqFastTypeQAck HumaDutStqFastTypeQIdentity HumaDutStqFastTypeQOrigin HumaDutStqFastTypeQPeek HumaDutStqFastTypeQPendingHistory HumaDutStqFastTypeQPendingTools HumaDutStqFastTypeQPlain HumaDutStqFastTypeQPulse HumaDutStqFastTypeQRProof HumaDutStqFastTypeQRing HumaDutStqFastTypeQValid HumaDutStqFastTypeQWbPort HumaDutTrace HumaDutWbRobEnqueue HumaDutWbRobGeneration HumaDutWbRobLoadFire HumaDutWbRobRetained HumaDutStqFastTypeQFall HumaDutStqFastTypeQPulse HumaDutStqFastTypeQValid HumaDutStqFastTypeQSeen HumaDutStqFastTypeQBPayloadFault HumaDutStqFastTypeQAck HumaDutStqFastTypeQPendingTools HumaDutLoadCore.
Import LoadLogic.
From Huma Require Import HumaDutStqStaDeferred HumaDutStqStaVirtualTrace HumaDutStqStaHistory HumaDutStqArray HumaDutStqWrite HumaDutStqUpdate HumaDutPipelineSyncWire HumaDutReadZero.
From Huma Require Import HumaDutPipelineSyncLast HumaDutPipelineTrapDiag HumaDutPriority HumaDutSlots HumaDutStqFastTypeQNoA
 HumaDutPipelineTrapStepRecords HumaDutCsrIrq HumaDutRobDonePhysical HumaDutPipelineDiagStaRead HumaDutPipelineDiagStaVa HumaDutPipelineDataMatch
 HumaDutNpcDeepStaTlbCompete HumaDutNpcDeepStaTlbOwner HumaDutNpcDeepStaTlbPins.
Module PipelineDiagStaWriter.
Import PipelineSyncDrive.
Lemma port st b:(10<=b<13)%nat -> value_at st b=word st (Stq.id (PipelineDiagStaRead.result (b-10)%nat)).
Proof. intro I. assert (b=10%nat \/ b=11%nat \/ b=12%nat) as [->|[->| ->]] by lia;reflexivity. Qed.
Theorem vpn init env s j n t m k l:
 DutTrace.legal init env s (S j) ->
 Priority.event (env j) (env(S j)) (fst(s j)) (Slots.slot (env(S j))) ->
 StqFastTypeQNoA.rv32im s j ->
 CsrIrq.synchronous (fst(s j))=true -> word (fst(s j)) 89888=16 ->
 n=RobPhysical.index (fst(s j)) (Slots.slot (env(S j))) ->
 WbRobGeneration.origin env s j n t m -> (S t<k<j)%nat -> (l<3)%nat ->
 NpcDeepStaTlbCompete.request (fst(s k)) l ->
 pick (fst(s k)) 7 (NpcDeepStaTlbPins.rob (NpcDeepStaTlbOwner.lane_at l))=Z.of_nat n ->
 exists y,PipelineTrapDiag.written env s j=Some y /\ bitSlice y 12 32=PipelineDataMatch.va (fst(s k)) (4+l)%nat.
Proof.
 intros L E N Y Page Eq Origin T I V Id.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as NA.
 assert (Pg:PipelineTrapStepRecords.page s j) by (left;exact Page).
 subst n.
 destruct (PipelineSyncLast.split _ _ _ _ _ _ L E N Y Pg Origin) as (p&b&Time&Sel&Written&_).
 destruct Sel as [[Tag _]|[_ [B F]]];[congruence|].
 exists (value_at (fst(s p)) b). split;[exact Written|]. rewrite port by lia.
 exact (PipelineDiagStaVa.agree _ _ _ _ _ _ _ _ _ p (b-10)%nat P NA Origin T I V Id Time ltac:(lia) F).
Qed.
End PipelineDiagStaWriter.
