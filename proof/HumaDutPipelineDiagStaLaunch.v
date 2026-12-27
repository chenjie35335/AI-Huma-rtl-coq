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
From Huma Require Import HumaDutPipelineDiagStaUnique HumaDutRobDoneDispatch HumaDutStqFastTypeQBSinglePort.
Module PipelineDiagStaLaunch.
Import Frame StqFastTypeQBPayloadAge StqFastTypeQBWidthHistory.
Lemma member env s k q p:StqStaReplay.winner env s k q=Some p ->
 StqStaStage.member_port p /\ StqStaReplay.hit env s k q p=true.
Proof.
 intro W. unfold StqStaReplay.winner in W.
 repeat match type of W with context [if ?c then _ else _] => destruct c eqn:? end;
 inversion W;subst;(split;[unfold StqStaStage.member_port;cbn;auto|assumption]).
Qed.
Lemma parallel init env s t k m p q :
 DutTrace.legal init env s m -> StqStaStage.member_port p -> StqStaStage.member_port q ->
 routed env s m p t k -> routed env s m q t k -> p=q.
Proof.
 intros L P Q (i&I&R&W) (j&J&T&U).
 pose proof (proj1 (earlier _ _ _ _ _ _ U)) as A.
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ (S t) L ltac:(lia))) as [d H].
 destruct W as [B [K (w&V&X&Y)]].
 destruct (proj2 (proj2 U)) as (v&Z&D&C).
 pose proof (StqFastTypeQBWidthCompact.selected_index _ _ H _ _ K V Y) as F.
 pose proof (StqFastTypeQBWidthCompact.selected_index _ _ H _ _ K Z C) as G.
 assert (w=v) by lia. subst v.
 pose proof (StqFastTypeQBSinglePort.unique _ _ _ _ _ H V I J X D) as O. subst i.

 destruct (Frame.at_edge _ _ _ _ L) as [d1 H1].
 pose proof (PipelineDiagStaUnique.exclusive _ _ H1 _ _ _
   (proj1 (StqFastTypeAmoCause.index _ P)) (proj1 (StqFastTypeAmoCause.index _ Q)) J R T) as Eq.
 destruct P as [<-|[<-|[<-|[]]]],Q as [<-|[<-|[<-|[]]]];try reflexivity;discriminate.
Qed.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j n t m r:nat) (q:Z).
Hypothesis L:DutTrace.legal init env s j.
Hypothesis N:StqFastTypeQPlain.no_atomic s j.
Hypothesis O:WbRobGeneration.origin env s j n t m.
Hypothesis R:(S t<r<j)%nat.
Hypothesis Q:0<=q<64.
Hypothesis W:StqFastTypeQExact.writer (fst(s(S t))) q m.
Hypothesis C:forall u,(S t<u<r)%nat -> SqNextControl.fresh (fst(s u)) q=false.
Lemma owner h:(S t<h<=r)%nat -> StqFastTypeQIdentity.stored (fst(s h)) q=Z.of_nat n.
Proof.
 intro B. pose proof (MatchPath.earlier _ _ _ _ h L ltac:(lia)) as D.
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ (S t) L ltac:(lia))) as [d H].
 assert (F:SqNextControl.fresh (fst(s(S t))) q=true).
 { apply (proj2 (StqFastTypeQExact.every _ _ H q Q)). exists m. split;[exact W|].
   intros k K. exact (StqFastTypeQExact.unique _ _ _ _ W K). }
 destruct (StqFastTypeQIdHistory.history _ _ _ (S t) _ _ D ltac:(lia) Q) as [[Y _]|(a&b&U&X&E&_)].
 { rewrite (Y _ ltac:(split;[apply le_n|exact (proj1 B)])) in F. discriminate. }
 assert (D0:a=S t).
 { destruct (Nat.eq_dec a (S t));[assumption|].
   destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ a L ltac:(lia))) as [du Hu].
   pose proof (proj2 (StqFastTypeQExact.every _ _ Hu _ Q)
     (ex_intro _ b (conj X (fun l V=>StqFastTypeQExact.unique _ _ _ _ X V)))) as A.
   rewrite (C a ltac:(lia)) in A. discriminate. }
 subst a. rewrite (StqFastTypeQExact.unique _ _ _ _ X W) in E.
 exact (eq_trans E (proj2 (proj2 O))).
Qed.
Lemma launch u p:(S t<=u /\ S u<=r)%nat -> StqStaStage.member_port p ->
 StqStaReplay.hit env s (S u) q p=true -> trigger env s u p /\ routed env s u p t m.
Proof.
 intros U P A.
 pose proof (proj1 (proj2 (WbRobGeneration.held _ _ _ _ _ _ O))) as Bound.
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ (S t) L ltac:(lia))) as [d H].
 destruct (NpcDeepStaTlbDirect.origin _ _ _ _ _ (S t) u q p L N
    (proj1 (WbRobEnqueue.selected _ _ _ _ H Bound (proj2 O))) ltac:(lia) Q P A (owner (S u) ltac:(lia)))
 as [Tr (v&b&Y&T&Target&Slot)].
 assert (v=t).
 { destruct (Nat.eq_dec v t);[assumption|].
   destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ (S v) L ltac:(lia))) as [du Hu].
   pose proof (proj1 (WbRobEnqueue.selected _ _ _ _ Hu Bound Target)) as A0.
   rewrite (proj2 (proj2 (proj1 O)) (S v) ltac:(lia)) in A0. discriminate. }
 subst v. rewrite (WbRobEnqueue.same _ _ _ _ _ H Target (proj2 O)) in Y. exact (conj Tr Y).
Qed.
Lemma same u v p b:(S t<u<=r)%nat -> (S t<v<=r)%nat ->
 StqStaReplay.winner env s u q=Some p -> StqStaStage.member_port b -> StqStaReplay.hit env s v q b=true ->
 u=v /\ p=b.
Proof.
 intros U V A B D. destruct (member _ _ _ _ _ A) as [P F].
 destruct u as [|u],v as [|v];try lia.
 destruct (launch u p ltac:(lia) P F) as [G X]. destruct (launch v b ltac:(lia) B D) as [G1 Y].
 destruct (Nat.lt_trichotomy u v) as [Z|[Z|Z]].
 - exact (False_rect _ (StqFastTypeQBSingleUnique.once _ _ _ _ _ u v p b (MatchPath.earlier _ _ _ _ v L ltac:(lia)) Z P G B X Y)).
 - subst v. split;[reflexivity|]. exact (parallel _ _ _ _ _ _ _ _ (MatchPath.earlier _ _ _ _ u L ltac:(lia)) P B X Y).
 - exact (False_rect _ (StqFastTypeQBSingleUnique.once _ _ _ _ _ v u b p (MatchPath.earlier _ _ _ _ u L ltac:(lia)) Z B G1 P Y X)).
Qed.
End Run.
End PipelineDiagStaLaunch.
