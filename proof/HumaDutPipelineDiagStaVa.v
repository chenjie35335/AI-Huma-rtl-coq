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
From Huma Require Import HumaDutPipelineDiagStaLaunch HumaDutPipelineDiagStaAge HumaDutPipelineDiagStaPrior HumaDutPipelineStoreWalkOrigin HumaDutPipelineDataMatch HumaDutStqStaHistory.
Module PipelineDiagStaVa.
Import Frame StqFastTypeQBPayloadValid NpcDeepStaTlbCompete.
Local Opaque StqStaReplay.winner.
Section Run.

Variables (init:State) (env:nat->State) (s:nat->IFF) (j n t m r:nat) (q:Z).
Hypothesis L:DutTrace.legal init env s j.
Hypothesis N:StqFastTypeQPlain.no_atomic s j.
Hypothesis O:WbRobGeneration.origin env s j n t m.
Hypothesis R:(S t<r<j)%nat.
Hypothesis Q:0<=q<64.
Hypothesis W:StqFastTypeQExact.writer (fst(s(S t))) q m.
Hypothesis C:forall u,(S t<u<r)%nat -> SqNextControl.fresh (fst(s u)) q=false.
Variables (u:nat) (p:StqStaStage.port).
Hypothesis A:(S t<u<=r)%nat.
Hypothesis X:StqStaReplay.winner env s u q=Some p.
Lemma only v b:(S t<v<=r)%nat -> StqStaStage.member_port b -> StqStaReplay.hit env s v q b=true -> u=v /\ p=b.
Proof. intro B. exact (PipelineDiagStaLaunch.same _ _ _ _ _ _ _ _ _ L N O R Q W C u v p b A B X). Qed.
Lemma silent v:(S t<v<=r)%nat -> u<>v -> StqStaReplay.winner env s v q=None.
Proof.
 intros V F. destruct (StqStaReplay.winner env s v q) as [b|] eqn:Y;[|reflexivity].
 destruct (PipelineDiagStaLaunch.member _ _ _ _ _ Y) as [D G]. exact (False_rect _ (F (proj1 (only _ _ V D G)))).
Qed.
Lemma stable k:(u<k<=r)%nat -> StqStaHistory.addr env s k q=StqStaReplay.va env s u p.
Proof.
 unfold StqStaHistory.addr. induction k as [|k IH];intros B;[lia|].
 cbn [StqStaHistory.follow]. unfold StqStaHistory.virtual at 1.
 pose proof (C k ltac:(lia)) as Z. unfold SqNextControl.fresh in Z.
 rewrite Z. destruct (Nat.eq_dec k u) as [->|D].
 - rewrite X. change (StqStaReplay.va env s u p mod 2^32=StqStaReplay.va env s u p).
   unfold StqStaReplay.va. now rewrite Z.mod_mod by lia.
 - rewrite (silent k ltac:(lia) ltac:(lia)). exact (IH ltac:(lia)).
Qed.
Lemma pending k:(S t<k<=r)%nat -> available (fst(s k)) q 21=true -> (u<k)%nat.
Proof.
 induction k as [|k IH];intros B V;[lia|].
 rewrite (proj1 (StqFastTypeQBPayloadValid.step _ _ _ k q (MatchPath.earlier _ _ _ _ (S k) L ltac:(lia)) Q)) in V.
 unfold more in V.
 destruct (Nat.eq_dec k (S t)) as [E|D].
 - subst k. destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ (S t) L ltac:(lia))) as [d H].
   assert (F:SqNextControl.fresh (fst(s(S t))) q=true).
   { apply (proj2 (StqFastTypeQExact.every _ _ H q Q)). exists m. split;[exact W|].
     intros b K. exact (StqFastTypeQExact.unique _ _ _ _ W K). }
   rewrite F in V. discriminate.
 - destruct (Nat.eq_dec k u);[lia|].
   rewrite (C k ltac:(lia)),(sta_route _ _ _ _ q (MatchPath.earlier _ _ _ _ k L ltac:(lia)) Q),
     (silent k ltac:(lia) ltac:(lia)) in V. cbn [present] in V. rewrite orb_false_r in V.
   specialize (IH ltac:(lia) V);lia.
Qed.
Lemma addr k v:(S t<k<=r)%nat -> NpcDeepStaTlbOrigin.detail env s k q v -> v=StqStaReplay.va env s u p.
Proof.
 intros K [[V [_ [_ E]]]|(l&I&S0&D&Va)].
 - rewrite E. apply stable. split;[exact (pending _ K V)|lia].
 - destruct (NpcDeepStaTlbRouteVA.hit _ _ _ _ _ _ (MatchPath.earlier _ _ _ _ k L ltac:(lia)) I S0 D) as [P Y].
   destruct (only _ _ K P Y) as [-> ->]. exact Va.
Qed.
End Run.
Lemma agree init env s j n t m k l p b :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 WbRobGeneration.origin env s j n t m -> (S t<k<j)%nat -> (l<3)%nat -> request (fst(s k)) l ->
 Bus.pick (fst(s k)) 7 (NpcDeepStaTlbPins.rob (NpcDeepStaTlbOwner.lane_at l))=Z.of_nat n ->
 (S t<p<j)%nat -> (b<3)%nat ->
 LoadLogic.flag (fst(s p)) (Stq.id (fst (StqFastTypeQPulse.gate b n)))=true ->
 bitSlice (Bus.word (fst(s p)) (Stq.id(PipelineDiagStaRead.result b))) 12 32=PipelineDataMatch.va (fst(s k)) (4+l)%nat.
Proof.
 intros L N O T I V Id P B F.
 pose proof (MatchPath.earlier _ _ _ _ p L ltac:(lia)) as Dp.
 pose proof (MatchPath.earlier _ _ _ _ k L ltac:(lia)) as Dk.
 rewrite (PipelineDiagStaRead.payload _ _ _ _ _ Dp B),(PipelineStoreWalkOrigin.vpn _ _ _ _ _ Dk I).
 destruct (PipelineDrobStaFlag.writer _ _ _ _ _ _ _ _ _ L N O T I V Id) as (Q&W&C).
 destruct (PipelineDiagStaAge.generation _ _ _ _ _ _ _ _ _ L N O P B F) as (Q0&G&Pending).
 set (q:=slot (fst(s k)) l) in *.
 assert (Same:StqFastTypeQValid.target (fst(s p)) b=q).
 { exact (eq_trans (eq_sym (proj2 (proj2 (proj1 (proj2 G))))) (proj2 (proj2 W))). }
 rewrite Same in G,Pending |- *.
 destruct (PipelineDiagStaPrior.before _ _ _ _ _ _ _ Dp Q G Pending) as (u&w&U&X).
 set (r:=Nat.max k p).
 assert (R:(S t<r<j)%nat) by (unfold r;lia).
 assert (Y:forall h,(S t<h<r)%nat -> SqNextControl.fresh (fst(s h)) q=false).
 { intros h J. unfold r in J. destruct (lt_dec h k);[apply C;lia|].
   exact (proj2 (proj2 (proj2 (proj2 G) h ltac:(lia))) ltac:(lia)). }
 assert (A:(S t<u<=r)%nat) by (unfold r;lia).
 pose proof (stable _ _ _ _ _ _ _ _ _ L N O R Q W Y u w A X p ltac:(unfold r;lia)) as E.
 pose proof (addr _ _ _ _ _ _ _ _ _ L N O R Q W Y u w A X k _ ltac:(unfold r;lia)
   (PipelineDiagStaAge.detail _ _ _ _ _ Dk I V Q)) as H.
 now rewrite E,H.
Qed.
End PipelineDiagStaVa.
