From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.

Import Bus ReadZero.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutExLoadMux.
Import ExLoadMux.

From Huma Require Import HumaDutExLoadPort HumaDutCapture HumaDutLdOwnerRead
 HumaDutNpcDeepLdIqLsuStage HumaDutNpcDeepLdIqLsuPairs.
Import Select NpcDeepLdIqLsuStage.
From Huma Require Import HumaDutPipelineEpochArray HumaDutPipelineEpochAccess.
From Huma Require Import HumaDutPipelineEpoch HumaDutExLoadArray HumaDutExLoadMeta
 HumaDutNpcDeepStaTlbPins HumaDutStqWrite.
From Huma Require Import HumaDutNpcDeepStaTlbLdArray.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutNpcDeepLdSample HumaDutWbRobRetained.
Import WbRobRetained.
From Huma Require Import HumaDutStqWrite HumaDutNpcDeepLdArrival HumaDutLdOwnerHistory.
Import NpcDeepLdSample.
From Huma Require Import HumaDutNpcDeepLdWindow HumaDutStqFastTypeQPlain.
Import NpcDeepLdWindow NpcDeepLdArrival.
From Huma Require Import HumaDutNpcDeepLdIqUnique.

From Huma Require Import HumaDutNpcDeepLdIqGuard.
Import StqWrite LdOwnerHistory NpcDeepLdIqGuard.

From Huma Require Import HumaDutWbRobNonzero.

Import WbRobRetained NpcDeepLdWindow.

From Huma Require Import HumaDutNpcDeepLdIqActiveAge HumaDutNpcDeepLdIqRelease
 HumaDutNpcDeepLdIqReturn HumaDutPipelineJoint HumaDutPipelineCoverage HumaDutLdOwnerHistory.
From Huma Require Import HumaDutExLoadLast HumaDutExLoadResolve.

From Huma Require Import HumaDutExLoadAgHistory HumaDutExLoadOrigin HumaDutExLoadObserver.

From Huma Require Import HumaDutPipelineLoadAgDecode HumaDutPipelineLoadAgLatch HumaDutPipelineAgPacket
 HumaDutPipelineLoadPaAccept HumaDutCsrPathFlow HumaDutCsrPathIqRs1 HumaDutExLoadAgIssue
 HumaDutNpcDeepLdIqLsuPort HumaDutNpcDeepLdAg HumaDutExLoadAgHistory HumaDutExLoadAgFinal HumaDutNpcDeepLdSample.
From Huma Require Import HumaDutNpcDeepLdIqAgAge HumaDutNpcDeepLdIqLsuBack HumaDutNpcDeepLdArrival.
From Huma Require Import HumaDutNpcDeepSrcFlow.
From Huma Require Import HumaDutLdOwnerRead HumaDutWbRobGeneration HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutLdOwnerUpdate HumaDutWbRobEdge.
From Huma Require Import HumaDutPipelineDrobLd HumaDutNpcDeepStaTlbLdLive HumaDutNpcDeepStaTlbOwner HumaDutNpcDeepStaTlbPins HumaDutNpcDeepLdIqLsuFault HumaDutLdOwnerHistory HumaDutNpcDeepLdIqLsuBack.

From Huma Require Import HumaDutPipelineDrobFlag HumaDutPipelineLoadGeneration HumaDutNpcDeepStaTlbLdLive
 HumaDutNpcDeepStaTlbLdGate HumaDutPipelineRobGeneration HumaDutPipelineDrobLdAge.
From Huma Require Import HumaDutLdOwnerOrigin HumaDutNpcDeepLdKeep.
From Huma Require Import HumaDutPipelineL1Unique HumaDutPipelineLoadPaMode HumaDutNpcDeepLdIqLsuTlMux
 HumaDutPipelineLoadPaSource HumaDutPipelineLoadPaAccept HumaDutPipelineLoadPaVa HumaDutPipelineLoadPaRead HumaDutPipelineLoadPaForward
 HumaDutPipelineAgUnique HumaDutNpcDeepLdIqRpUnique HumaDutPipelineRpUnique HumaDutNpcDeepLdIqRpResident
 HumaDutNpcDeepStaTlbLdGate HumaDutPipelineLoadAgOwner HumaDutExLoadAgUpdate HumaDutNpcDeepLdAg HumaDutExLoadMux.
From Huma Require Import HumaDutPipelineDiagLoadReq HumaDutPipelineDiagLoadPins HumaDutPipelineDiagLoadRead
 HumaDutPipelineLoadPfFlags HumaDutPipelineLoadPfPort HumaDutWbRobLanes HumaDutPipelineDrobLdAge HumaDutNpcDeepLdIqClash
 HumaDutNpcDeepLdDistinct HumaDutNpcDeepLdIntact HumaDutNpcDeepLdIqLifetime HumaDutPipelineDataMatch
 HumaDutPipelineDrobLoadVa HumaDutNpcDeepLoadTlbLane HumaDutWbRobEnqueue.
From Huma Require Import HumaDutLdOwnerShift.
From Huma Require Import HumaDutPipelineDiagLoadVa HumaDutPipelineDiagLoadFault HumaDutPipelineSyncDirection
 HumaDutPipelineSyncDrive HumaDutPipelineSyncSelected HumaDutPipelineTrapDiag HumaDutPipelineTrapStepPulse HumaDutPipelineTrapStepRecords
 HumaDutCsrIrq HumaDutRobDonePhysical HumaDutStqFastTypeQNoA HumaDutPriority HumaDutSlots.
Module PipelineDiagLoadWriter.
Import PipelineSyncDrive NpcDeepStaTlbLdArray PipelineDiagLoadPins.
Lemma port st b:(6<=b<10)%nat -> value_at st b=word st (ReadZero.id(outp b)).
Proof. intro I. assert (b=6%nat \/ b=7%nat \/ b=8%nat \/ b=9%nat) as [->|[->|[->| ->]]] by lia;reflexivity. Qed.
Theorem vpn init env s j n t m k l:
 DutTrace.legal init env s (S j) ->
 Priority.event (env j) (env(S j)) (fst(s j)) (Slots.slot (env(S j))) ->
 StqFastTypeQNoA.rv32im s j ->
 CsrIrq.synchronous (fst(s j))=true -> word (fst(s j)) 89888=32 ->
 n=RobPhysical.index (fst(s j)) (Slots.slot (env(S j))) ->
 WbRobGeneration.origin env s j n t m -> (S t<k<j)%nat -> (14<=l<18)%nat ->
 NpcDeepStaTlbLdGate.sent (fst(s k)) l ->
 pick (fst(s k)) 7 (NpcDeepStaTlbPins.rob (lane l))=Z.of_nat n ->
 exists y,PipelineTrapDiag.written env s j=Some y /\ bitSlice y 12 32=PipelineDataMatch.va (fst(s k)) (l-14)%nat.
Proof.
 intros L E N Y Page Eq Origin T I V Id.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as NA.
 assert (Pg:PipelineTrapStepRecords.page s j) by (right;exact Page).
 destruct (PipelineSyncSelected.last _ _ _ _ L E N Y Pg) as (a&u&p&b&O0&Time&B&F&Written&Silent).
 rewrite <-Eq in O0,F,Silent.
 destruct (WbRobGeneration.unique _ _ _ _ _ _ _ _ _ P Origin O0) as [<- <-].
 pose proof (proj2 (PipelineSyncDirection.port _ _ _ _ _ _ _ _ _ L E N Y Pg Eq Origin Time B F) Page) as U.
 unfold fires in F. rewrite (proj2 (Nat.ltb_lt _ _) U) in F. destruct F as [Active R].
 exists (value_at (fst(s p)) b). split;[exact Written|]. rewrite port by lia.
 rewrite (PipelineTrapStepPulse.first _ _ _ _ L E Y) in Eq. subst n.
 pose proof (PipelineDiagLoadFault.last _ _ _ _ _ _ p b P NA Origin Time ltac:(lia) Active R Silent Page) as Fault.
 exact (PipelineDiagLoadVa.agree _ _ _ _ _ _ _ _ _ p b P NA Origin T I V Id Time ltac:(lia) Fault R).
Qed.
End PipelineDiagLoadWriter.
