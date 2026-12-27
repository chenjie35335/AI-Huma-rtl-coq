From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutStqStaRequest.

From Huma Require Import HumaDutStqStaHistory HumaDutStqStaStage HumaDutStqStaFields.
From Huma Require Import HumaDutNpcDeepStaTlbLane.
From Huma Require Import HumaDutStqFastTypeQBPayload
 HumaDutStqFastTypeQBPayloadAge HumaDutStqFastTypeQBPayloadRoutes HumaDutStqFastTypeQBSingleControl
 HumaDutStqFastTypeQBSingleUnique HumaDutStqFastTypeQBSingleClosed HumaDutStqFastTypeQPlain
 HumaDutFrontRetired HumaDutNpcDeepStaTlbStore HumaDutMatchPath.
From Huma Require Import HumaDutStqFastTypeQBPayloadReady HumaDutStqFastTypeQBPayloadValid
 HumaDutStqFastTypeQBPayloadFault HumaDutStqStaResult HumaDutNpcDeepStaTlbMode HumaDutSqNextControl HumaDutEdge HumaDutStqUpdate.
From Huma Require Import HumaDutNpcDeepStaTlbFinished HumaDutNpcDeepStaTlbOrigin HumaDutNpcDeepStaTlbRouteVA
 HumaDutNpcDeepStaTlbCompete HumaDutNpcDeepStaTlbOpen HumaDutNpcDeepStaTlbRank HumaDutNpcDeepStaTlbDirect HumaDutPriority HumaDutStqFastTypeQIdentity HumaDutFrame HumaDutStqFastTypeQBPort
 HumaDutStqFastTypeQBTarget HumaDutStqWrite HumaDutStq HumaDutBus.
From Huma Require Import HumaDutNpcDeepLoadTlbClass HumaDutNpcDeepStaTlbPeek HumaDutNpcDeepStaTlbOwner HumaDutNpcDeepStaTlbPins
 HumaDutNpcDeepTagUnited HumaDutStqFastTypeQRProof HumaDutStqFastTypeQRing HumaDutStqFastTypeQBWidthHistory
 HumaDutStqFastTypeQIssue HumaDutWbRobEnqueue HumaDutWbRobEdge HumaDutRobDoneHistory HumaDutStqFastTypeQOrigin.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutEdge HumaDutStqStaMode HumaDutStqProtocol HumaDutLoadHistory
 HumaDutGprOrigin HumaDutGprOriginMatch HumaDutSlots HumaDutStqStaStage
 HumaDutPipelineStoreReport HumaDutPipelineSv32Store HumaDutStqFastTypeQBPayload HumaDutStqFastTypeQBPayloadAge
 HumaDutNpcDeepStaTlbMap HumaDutNpcDeepStaTlbStore HumaDutNpcDeepStaTlbRecord
 HumaDutNpcDeepStaTlbWitness HumaDutNpcDeepStaTlbLookup HumaDutNpcDeepStaTlbStable HumaDutNpcDeepStaTlbLane
 HumaDutPriority HumaDutStqFastTypeQNoA HumaDutIrqWinner HumaDutPipelineAddress
 HumaDutPipelineStoreStall HumaDutStqStaWitness HumaDutCsrEvent.
Import NpcDeepStaTlbLane.
From Huma Require Import HumaDutNpcDeepLdIqClash HumaDutNpcDeepLdState HumaDutNpcDeepLdKeep
 HumaDutNpcDeepLdIssue HumaDutCsrPathIqLoadPending HumaDutNpcDeepLdWindow HumaDutNpcDeepTagUnited HumaDutFrontRetired
 HumaDutRobDonePhysical HumaDutRobDoneAllocation HumaDutWbRobRetained HumaDutStqFastTypeQPlain
 HumaDutStqFastTypeQOrigin HumaDutStqFastTypeQLink HumaDutWbRobEnqueue HumaDutLdOwnerOrigin
 HumaDutNpc HumaDutLdOwnerRead HumaDutMatchPath.
From Huma Require Import HumaDutStqFastTypeQBalance HumaDutStqFastTypeQFree HumaDutStqFastTypeQIssue
 HumaDutStqFastTypeQRank HumaDutStqFastTypeQOwned HumaDutStqFastTypeQRWindow HumaDutStqFastTypeQRInventory
 HumaDutStqFastTypeQRReady HumaDutStqFastTypeQRProof HumaDutStqFastTypeQRAll HumaDutStqFastTypeQAck
 HumaDutStqFastTypeQIdentity HumaDutStqFastTypeQRing HumaDutSqCursor HumaDutRobDoneCapacity HumaDutRobDoneHistory
 HumaDutRobDoneEnqueue HumaDutStqFastTypeQBTrace HumaDutStqTrace.
From Huma Require Import HumaDutNpcDeepStaTlbDone HumaDutNpcDeepStaTlbRank
 HumaDutStqFastTypeQBPayloadFault HumaDutMemReadyStore.
From Huma Require Import HumaDutSqNextWb.
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutLdEnable.

From Huma Require Import HumaDutStqFastTypeQExact.

From Huma Require Import HumaDutStqFastTypeQPendingTools.
From Huma Require Import HumaDutStqFastTypeQPendingOne.

From Huma Require Import HumaDutStqFastTypeQExact.

From Huma Require Import HumaDutNpcDeepJalFront.

From Huma Require Import HumaDutMatchPath.

From Huma Require Import HumaDutStqFastTypeQBPayload HumaDutStqStaFields HumaDutStqDataIssue.
From Huma Require Import HumaDutStqFastTypeQBPayloadAge HumaDutStqStaResult HumaDutStqProtocol
 HumaDutLoadHistory.
From Huma Require Import HumaDutStqFastTypeQBPayloadRoutes.

From Huma Require Import HumaDutStqFastTypeQBReceipt HumaDutStqFastTypeQBPayloadFault
 HumaDutStqFastTypeQBPayloadNotify HumaDutStqFastTypeQBPayloadReady.
From Huma Require Import HumaDutStqFastTypeQBUnited.
From Huma Require Import HumaDutStqFastTypeQBFNotify HumaDutStqFastTypeQBDDecoded HumaDutStqFastTypeQBSuccess HumaDutStqFastTypeQBSingleClosed HumaDutStqFastTypeQBSingleControl HumaDutStqFastTypeQBSource HumaDutStqFastTypeQBDelivered HumaDutStqFastTypeQBPayloadValid.
From Huma Require Import HumaDutMemReadyPermit HumaDutMemReadyRing HumaDutMemReadyDone
 HumaDutMemReadyFinal HumaDutMemReady HumaDutContNextGate HumaDutContNextHistory HumaDutStqCommit
 HumaDutModeEvent HumaDutEdgeRetire HumaDutExistence HumaDutContinuation HumaDutEnvironment
 HumaDutStqFastTypeQBFReplay HumaDutStqFastTypeQBPayloadSeen HumaDutStqFastTypeQWalk
 HumaDutStqFastTypeQOpClass HumaDutStqFastTypeNormal HumaDutStqFastTypeQPlain HumaDutStq
 HumaDutGprOriginCommit HumaDutGprOriginLink HumaDutSharedIssue HumaDutSqNextReplay
 HumaDutSqNextControl HumaDutExLoadRetire HumaDutMatchReplay HumaDutStqDataHit HumaStore.
From Huma Require Import HumaDutPipelineExtend HumaDutStqUpdate.
From Huma Require Import HumaDutPipelineStoreResidual HumaDutPipelineStoreGenerationFf
 HumaDutPipelineStoreGenerationMux HumaDutPipelineRobGeneration HumaDutLdOwnerOrigin
 HumaDutStqFastTypeQBPaidResident HumaDutWbRobGeneration.

From Huma Require Import HumaDutPipelineDrobFlag HumaDutPipelineStqDirect HumaDutStqFastTypeQIdHistory
 HumaDutNpcDeepStaTlbArray HumaDutMemReadyQueue HumaDutStqArray HumaDutStqFastTypeQBTrace
 HumaDutWbRobGeneration HumaDutStqFastTypeQExact HumaDutStqFastTypeQIssue HumaDutPipelineStoreGenerationFf.
From Huma Require Import HumaDutWbRobOwner.
Local Opaque StqArray.array.
From Huma Require Import HumaDutPipelineDiagStaRead HumaDutStqFastTypeQValid HumaDutStqFastTypeQPulse HumaDutPipelineDrobStaFlag HumaDutStqFastTypeQBTrace HumaDutNpcDeepStaTlbOnce HumaDutStqFastTypeQPendingTools HumaDutLoadCore HumaDutStqFastTypeQBWidthHistory HumaDutStqFastTypeQBSingleUnique HumaDutNpcDeepStaTlbVaddr HumaDutStqStaFields HumaDutNpcDeepStaTlbDone HumaDutStqFastTypeQBPayloadValid HumaDutStqFastTypeQBPayloadSeen HumaDutStqFastTypeQBPayloadFault HumaDutStqFastTypeAmoCause HumaDutStqFastTypeQBWidthCompact HumaDutStqFastTypeQBSinglePort HumaDutStqFastTypeQBSingleClosed HumaDutStqFastTypeQIdentity HumaDutStqFastTypeQIdOr.
Module PipelineDiagStaAge.
Import Frame StqFastTypeQBPayload StqFastTypeQBPayloadAge NpcDeepStaTlbCompete.
Lemma generation init env s j n a p b m :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 WbRobGeneration.origin env s j n a m -> (S a<p<j)%nat -> (b<3)%nat ->
 LoadLogic.flag (fst(s p)) (Stq.id (fst (StqFastTypeQPulse.gate b n)))=true ->
 let q:=StqFastTypeQValid.target (fst(s p)) b in
 0<=q<64 /\ StqFastTypeQBTrace.generation env s p q (S a) m /\
 StqFastTypeQPendingTools.pending (fst(s p)) q=true.
Proof.
 intros L N O P B V q.
 pose proof (proj1 (proj2 (WbRobGeneration.held _ _ _ _ _ _ O))) as Bound.
 pose proof (MatchPath.earlier _ _ _ _ p L ltac:(lia)) as D.
 destruct (PipelineDiagStaRead.witness _ _ _ _ _ _ D ltac:(lia) Bound B V) as (Q&M&K&W).
 destruct (PipelineStqDirect.age _ _ _ _ _ _ _ _ _ L N Bound O P Q K M) as (u&l&T&G).
 pose proof (NpcDeepStaTlbOnce.owner _ _ _ _ _ _ _ D Q G p ltac:(pose proof (proj1 G);lia)) as R.
 pose proof (proj1 G) as U.
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ u D ltac:(lia))) as [d H].
 assert (Y:WbRobEnqueue.targets (fst(s u)) n l) by exact (conj (proj1 (proj1 (proj2 G))) (eq_trans (eq_sym R) M)).
 assert (Same:u=S a).
 { destruct (Nat.eq_dec u (S a));[assumption|].
   pose proof (proj2 (proj2 (proj1 O)) u ltac:(lia)) as Clear.
   rewrite (proj1 (WbRobEnqueue.selected _ _ _ _ H Bound Y)) in Clear. discriminate. }
 subst u. rewrite (WbRobEnqueue.same _ _ _ _ _ H Y (proj2 O)) in G.
 exact (conj Q (conj G W)).
Qed.
Lemma detail init env s t l : DutTrace.legal init env s t -> (l<3)%nat -> request (fst(s t)) l ->
 let q:=slot (fst(s t)) l in 0<=q<64 ->
 NpcDeepStaTlbOrigin.detail env s t q (StqStaRequest.request_at env s t (NpcDeepStaTlbLane.path_at l)).
Proof.
 intros D I V q Q. destruct (Frame.at_edge _ _ _ _ D) as [d H].
 pose proof (contains _ _ _ _ H Q I V eq_refl) as C0.
 destruct (proj1 (decoder _ _ (port l) _ H Q ltac:(destruct l as [|[|[|l]]];[now left|now right;left|now right;right|lia])) C0) as [W _].
 assert (X:NpcDeepStaTlbOrigin.detail env s t (slot (fst(s t)) l)
             (StqStaRequest.request_at env s t (NpcDeepStaTlbLane.path_at l))).
 { destruct l as [|[|[|l]]].
   - exact (NpcDeepStaTlbOrigin.chosen_detail _ _ _ _ D StqFastTypeQBPort.t0 (or_introl eq_refl) W).
   - exact (NpcDeepStaTlbOrigin.chosen_detail _ _ _ _ D StqFastTypeQBPort.t1 (or_intror (or_introl eq_refl)) W).
   - exact (NpcDeepStaTlbOrigin.chosen_detail _ _ _ _ D StqFastTypeQBPort.t2 (or_intror (or_intror eq_refl)) W).
   - lia. }
 exact X.
Qed.
End PipelineDiagStaAge.
