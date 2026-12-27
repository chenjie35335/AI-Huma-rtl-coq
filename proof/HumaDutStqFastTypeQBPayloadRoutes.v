From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutStateNextBundlePins HumaDutStateNextBundle HumaDutPc
 HumaDutStateNextRefine HumaDutStateNextOverwrite HumaDutStateNextCollision
 HumaDutArb HumaDutArbWriter HumaDutArbHistory HumaDutArbResults HumaDutArbReplay HumaDutPrfWriter.
From Huma Require Import HumaDutStateNextTimeline HumaDutStateNextVisible
 HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutWbRobOrigin HumaDutWbRobRetained
 HumaDutRobDonePhysical HumaDutRobDoneCursor HumaDutRobDonePort HumaDutMatchDispatch.
From Huma Require Import HumaDutStateNextOwner HumaDutStateNextProducer HumaDutWbRobEdge
  HumaDutWbRobAlloc HumaDutWbRobTagTrace HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutStateNextLocal HumaDutStateNextAge HumaDutStateNextInvariant
 HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite
 HumaDutWbRobEnqueue HumaDutWbRobOwned HumaDutWbRobDispatch HumaDutWbRobGeneration
 HumaDutWbRobHistory HumaDutWbRobOrdinary HumaDutRobDoneEnqueue HumaDutRobDoneRetention
 HumaDutRobDoneAllocation HumaDutRobDoneSurvivor HumaDutRobDoneHistory.
From Huma Require Import HumaDutWbRobMask HumaDutGprOrigin HumaDutGprOriginCert
 HumaDutGprOriginMatch HumaDutMatchDecode HumaDutTrapLogic HumaDutReadRoute.
From Huma Require Import HumaDutGprOriginCommit HumaDutSqNextReplay HumaDutSqNextDispatch
 HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutMatchPipeEdge HumaDutMatchRoutes HumaDutMatchPath
 HumaDutMatchMux HumaDutMatchReplay HumaDutWbRobRest HumaDutWbRobCapture HumaDutStq
 HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutSqNextControl HumaDutSqNextPermit HumaDutMemReadyPermit
 HumaDutStqFastTypeOpen HumaDutStqFastTypeScPath HumaDutReclaim HumaDutCsrIrq HumaDutSqNextPins
 HumaDutLoadAddress HumaDutArbBus HumaDutStqTrace HumaDutReadRoute.
From Huma Require Import HumaDutSqCursor HumaDutStqUpdate HumaDutSqNextCert HumaDutStqDataForward HumaDutArbMarks HumaDutStqDataPath HumaDutRobDoneTally.
Import Stq StqWrite.
From Huma Require Import HumaDutStqFastTypeQWait HumaDutStqFastTypeQOrigin HumaDutStqFastTypeQLink HumaDutNpcNextGates HumaDutNpcNextExpect HumaDutNpcNextCarry HumaDutNpcNextTable HumaDutNpcNextPort HumaDutWbRobCommit HumaDutSqNextWb HumaDutSqNextFields HumaDutSqNextEntries HumaDutStqFastTypeQEdge HumaDutRobDoneProgress.
From Huma Require Import HumaDutStqFastTypeQFall HumaDutStqFastTypeQSeen HumaDutStqFastTypeQIssue
 HumaDutStqFastTypeQGrant HumaDutStqFastTypeQAddress HumaDutStqFastTypeQDecoded HumaDutStqFastTypeQCursor
 HumaDutStqFastTypeQLife HumaDutStqFastTypeQTag HumaDutStqFastTypeQPlain HumaDutStqFastTypeQRank
 HumaDutStqFastTypeQSend HumaDutStqCommit HumaDutNpc HumaDutLdEnable HumaDutSqNextGeneration.
From Huma Require Import HumaDutStqFastTypeQOpEdge HumaDutStqFastTypeQOpLink HumaDutStqFastTypeQOwned.
From Huma Require Import HumaDutStqFastTypeQOpAccess HumaDutLdOwnerClass HumaDutRobDoneOffers.
From Huma Require Import HumaDutStqFastTypeQOpClass.
From Huma Require Import HumaDutStqFastTypeQReady HumaDutStqFastTypeQFree HumaDutMemReadyStore HumaDutMemReadyRing.
From Huma Require Import HumaDutStqFastTypeQSurvive HumaDutStqFastTypeQWalk.
From Huma Require Import HumaDutStqFastTypeQKeep HumaDutStqFastTypeQBalance.
From Huma Require Import HumaDutStqArray HumaDutStqFastTypeQAccount HumaDutStqFastTypeQExact.
From Huma Require Import HumaDutStqFastTypeQIdLayout.
From Huma Require Import HumaDutStqFastTypeQIdentity HumaDutStqFastTypeQPins.
From Huma Require Import HumaDutStqFastTypeQIdCert HumaDutStqFastTypeQHit HumaDutStqFastTypeQReverse.
From Huma Require Import HumaDutStqFastTypeQIdMux HumaDutStqFastTypeQOwners HumaDutRobDoneDispatch.
From Huma Require Import HumaDutStqFastTypeQRoom HumaDutRobDoneSend.
From Huma Require Import HumaDutStqFastTypeQIdUnique HumaDutStqFastTypeQIdMatrix.
From Huma Require HumaStoreChecker.
From Huma Require Import HumaDutStqFastTypeQIdOr.
From Huma Require Import HumaDutSqNextWbPins HumaDutStqArray HumaDutStqRead HumaDutSqWbd HumaDutReadTree.
From Huma Require Import HumaDutStqFastTypeQPendingCheck HumaDutStqFastTypeQPendingTools.
From Huma Require Import HumaDutStqFastTypeQPendingOne.
From Huma Require Import HumaDutStqFastTypeQPendingHistory HumaDutStqFastTypeQRewindHistory HumaDutStqFastTypeQRewind
 HumaDutStqFastTypeQWalk HumaDutStqFastTypeQWbPort HumaDutStqFastTypeQIdHistory HumaDutStqFastTypeQPulse HumaDutStqFastTypeQPeek
 HumaDutStqFastTypeQValid HumaDutStqFastTypeQVector.
From Huma Require Import HumaDutStqFastTypeQAck HumaDutStqFastTypeQBalance HumaDutRobDoneRecovery HumaDutRobDoneCapacity.
From Huma Require Import HumaDutStqFastTypeQFront HumaDutNpcNextPacket HumaDutNpcDeepLaunch HumaDutNpcDeepRelay
 HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextDispatch.
From Huma Require Import HumaDutStqFastTypeQBranch.
From Huma Require Import HumaDutStqFastTypeQLaunch HumaDutStqFastTypeQNoA HumaDutStqFastTypeLink
 HumaDutRobDoneStep HumaDutRobDoneOrigin HumaDutRobDoneSpan HumaDutRobDoneOccupancy HumaDutSqPrefix.
From Huma Require Import HumaDutStqFastTypeQRing HumaDutWbRobIngress.
From Huma Require Import HumaDutStqFastTypeQREdge.
From Huma Require Import HumaDutStqFastTypeQRAge HumaDutStqFastTypeQCredit HumaStore HumaDutSqGates.
From Huma Require Import HumaDutStqFastTypeQRCursor HumaDutRobDoneSurvival.
From Huma Require Import HumaDutStqFastTypeQRInventory HumaDutStqFastTypeQStep HumaDutStqFastTypeQFree.
From Huma Require Import HumaDutStqFastTypeQRKeep.
From Huma Require Import HumaDutStqFastTypeQRReady HumaDutStqFastTypeQClamp HumaDutStqFastTypeQPop
 HumaDutStqFastTypeQCursor.
From Huma Require Import HumaDutStqFastTypeQRReset.
From Huma Require Import HumaDutStqFastTypeQRShift HumaDutRobDoneGrant.
From Huma Require Import HumaDutStqFastTypeQRFlush HumaDutIrqWindow.
From Huma Require Import HumaDutStqFastTypeQRRepair.
From Huma Require Import HumaDutStqFastTypeQRAll HumaDutStqFastTypeQIdentity HumaDutStqFastTypeQIdOr.
From Huma Require Import HumaDutStqFastTypeQRHit.
From Huma Require Import HumaDutStqFastTypeQRWindow.
From Huma Require Import HumaDutStqFastTypeQRMap.
From Huma Require Import HumaDutStqFastTypeQROpen.
From Huma Require Import HumaDutStqFastTypeQRProof HumaDutStqFastTypeQCutPrefix HumaDutRobDoneRoom.
From Huma Require Import HumaDutStqFastTypeQCutClamp HumaDutStqFastTypeQCutRotate.
From Huma Require Import HumaDutStqFastTypeQCutMap HumaDutStqFastTypeQCutWires HumaDutStqFastTypeQCutPath.
From Huma Require Import HumaDutStqFastTypeQCutMux.
From Huma Require Import HumaDutStqFastTypeQCutAgree.
From Huma Require Import HumaDutStqFastTypeQCutProof.
From Huma Require Import HumaDutStqFastTypeQCutTag HumaDutStqFastTypeQBDispatch HumaDutStqFastTypeQBClear HumaDutStqFastTypeQBCapture.
From Huma Require Import HumaDutStqFastTypeQBBirth .
From Huma Require Import HumaDutStqFastTypeQBTrace .
From Huma Require Import HumaDutStqFastTypeQBOrder .
From Huma Require Import HumaDutStqFastTypeQBSequence .
From Huma Require Import HumaDutStqFastTypeQBProtocol HumaDutStqFastTypeQBOrigin HumaDutStqFastTypeQBChronology HumaDutStqFastTypeQBTime HumaDutStqFastTypeQBPrefix.
From Huma Require Import HumaDutStqFastTypeQBDerived HumaDutStqFastTypeQBSpan HumaDutStqFastTypeQBNoKill HumaDutStqFastTypeQBNow HumaDutStqFastTypeQBNowEdge HumaDutStqFastTypeQBUnion HumaDutStqFastTypeQBSiblings.
From Huma Require Import HumaDutStqFastTypeQBKeep .
From Huma Require Import HumaDutStqFastTypeQBLife HumaDutStqFastTypeQBLaneOrder.
From Huma Require Import HumaDutStqFastTypeQBDispatchOrder HumaDutStqFastTypeQBSelection HumaDutStqFastTypeQBSlots.
From Huma Require Import HumaDutStqFastTypeQBGrantAt .
From Huma Require Import HumaDutStqFastTypeQBYounger HumaDutStqFastTypeQBCpEdge HumaDutStqFastTypeQBCpRead HumaDutStqFastTypeQBNonzero HumaDutStqFastTypeQBPositive.
From Huma Require Import HumaDutStqFastTypeQBCpStable .
From Huma Require Import HumaDutStqFastTypeQBCpOlder HumaDutNpcDeepTagOrder HumaDutWbRobEnqueue HumaDutRobDoneCapacity HumaDutRobDoneOccupancy HumaDutStqFastTypeQRAge HumaDutStqFastTypeQRing.
From Huma Require Import HumaDutStqFastTypeQBCpAge HumaDutStqFastTypeQRReady HumaDutStqFastTypeQRAll HumaDutStqFastTypeQRWindow.
From Huma Require Import HumaDutStqFastTypeQBCpQueue HumaDutStqFastTypeQRHit HumaDutStqFastTypeQRFlush HumaDutStqFastTypeQRShift HumaDutStqFastTypeQRKeep.
From Huma Require Import HumaDutStqFastTypeQBCpPaid HumaDutStqFastTypeQBCpFlush HumaDutStqFastTypeQBNowEdge HumaDutStqFastTypeQBSiblings.
From Huma Require Import HumaDutStqFastTypeQBPaidBirth HumaDutStqFastTypeQBalance HumaDutStqFastTypeQOwned HumaDutStqFastTypeQWalk HumaDutStqFastTypeQOpClass HumaDutStqFastTypeQRInventory HumaDutStqFastTypeQIssue HumaDutStqFastTypeQExact HumaDutStqFastTypeQCredit.
From Huma Require Import HumaDutStqFastTypeQBPaidCommit HumaDutStqFastTypeQBPaidBit HumaDutStqFastTypeQBReleaseEvent HumaDutStqFastTypeQBReleaseSpan HumaDutNpcDeepLifeGiven HumaDutNpcDeepTagHeld HumaDutStqFastTypeQBTagReplay HumaDutStqFastTypeQBReleasePins HumaDutStqFastTypeQBReleaseSrc HumaDutNpcDeepTagRelay HumaDutStqFastTypeQBPositive.
From Huma Require Import HumaDutStqFastTypeQBPaidOrder HumaDutStqFastTypeQBReleaseControl HumaDutNpcDeepTagUnited HumaDutStqFastTypeQBCpControl HumaDutStqFastTypeQBCpQueue HumaDutNpcDeepJalFront.
From Huma Require Import HumaDutStqFastTypeQBPaidResolve HumaDutRobDoneRetention HumaDutRobDoneAllocation HumaDutRobDoneBank HumaDutRobDoneProgress HumaDutRobDonePhysical HumaDutRobDoneHistory HumaDutStqFastTypeQLink HumaDutNpcDeepLifeWait HumaDutNpcDeepLifeWindow HumaDutNpcDeepTagOrder HumaDutStqFastTypeQRAge HumaDutStqFastTypeQBCpAge HumaDutRobDoneIndex HumaDutCsrIrq.
From Huma Require Import HumaDutStqFastTypeQBPaidResident HumaDutRobDoneGrant HumaDutReadRoute HumaDutNpcDeepLifeWait HumaDutNpcDeepLifeWindow.
From Huma Require Import HumaDutStqFastTypeQBPaidWindow HumaDutNpcDeepEpochEarlier HumaDutNpcDeepTagClaim HumaDutNpcDeepTagMarked HumaDutNpcDeepJointAlive HumaDutNpcDeepJointAll HumaDutNpcDeepJointLaunch HumaDutNpcNextPort HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcDeepLifeGiven HumaDutWbRobEnqueue.
From Huma Require Import HumaDutStqFastTypeQBPaidSeen HumaDutNpcDeepLifeAllocate HumaDutNpcDeepLifeCarry HumaDutNpcDeepJointKind HumaDutNpcDeepJointSilent HumaDutNpcNextDispatch HumaDutNpcNextPending HumaDutNpcNextExpect HumaDutWbRobEdge.
From Huma Require Import HumaDutStqFastTypeQBPaidPending .
From Huma Require Import HumaDutStqFastTypeQBPaidDeferred .
From Huma Require Import HumaDutStqFastTypeQBPaidControl HumaDutStqFastTypeQBRestorePrior HumaDutStqFastTypeQBUnited HumaDutRobDoneRecovery HumaDutNpcDeepLifeWait.
From Huma Require Import HumaDutStqFastTypeQBRestoreOwner .
From Huma Require Import HumaDutStqFastTypeQBRestoreControl HumaDutStqFastTypeQBPipeOrder HumaDutNpcDeepLifeGiven.
From Huma Require Import HumaDutStqFastTypeQBPipeHistory HumaDutStqFastTypeQBPipeType HumaDutStqFastTypeQBPositive HumaDutStqFastTypeQBSelection HumaDutStqFastTypeQBDecodeTag HumaDutStqFastTypeQBDecodePort HumaDutMatchPath HumaDutNpcNextExpect HumaDutWbRobEnqueue.
From Huma Require Import HumaDutStqFastTypeQBPipeControl HumaDutStqFastTypeQBPaidResident HumaDutStqFastTypeNormal HumaDutStqDataPort0 HumaDutStqDataMatch HumaDutStqDataHit HumaDutStqFastTypeQBPaidCommit.
From Huma Require Import HumaDutStqFastTypeQBPayload HumaDutStqFastTypeQBPayloadFire HumaDutNpcDeepGate HumaDutStqStaReg HumaDutStqStaStage HumaDutStqStaFields HumaDutStqStaRows HumaDutStqDataRows HumaDutStqDataSelect HumaDutStqDataHistory HumaDutStqDataSource HumaDutStqDataIssue HumaDutStqDataStage HumaDutStqStaHistory HumaDutStqStaWitness HumaDutStqFastCombined HumaDutStqFastMixed.
From Huma Require Import HumaDutStqFastTypeQBPayloadAge HumaDutStqStaOrigin HumaDutStqStaResult HumaDutStqProtocol HumaDutStqDataVersion HumaDutLoadHistory HumaDutLoadAddress.
Module StqFastTypeQBPayloadRoutes.

Import StqFastTypeQBPayload StqFastTypeQBPayloadAge.
Local Opaque StqUpdate.all StqUpdate.port_at StqStaReplay.winner StqDataIssue.selected_port StqFastMixed.coherent StqStaStage.advance.
Lemma unchanged env s j i a b : span env s j i a b ->
 forall t,(a<t<j)%nat -> flag_of (fst (s t)) (StqUpdate.alloc (StqUpdate.port_at (qid s j i)))=false.
Proof.
 intros [_ [_ [_ G]]] t X. exact (proj2 (proj2 (G t ltac:(lia))) ltac:(lia)).
Qed.
Lemma history {P:Type} (f:nat->option P) (a j:nat) :
 (exists r p,(a<r<j)%nat /\ f r=Some p) -> exists k p,last f a j k p.
Proof.
 induction j as [|j IH];intros (r&p&X&E);[lia|]. destruct (f j) as [u|] eqn:Y.
 - destruct j as [|k];[lia|]. exists k,u. split;[lia|]. split;[exact Y|intros;lia].
 - assert (r<>j) by congruence.
   destruct (IH ltac:(exists r,p;split;[lia|exact E])) as (m&v&D&A&C).
   exists m,v. split;[lia|]. split;[exact A|]. intros t T. destruct (Nat.eq_dec t j) as [->|B];[exact Y|apply C;lia].
Qed.
Lemma width start env s j i a b k p x :
 DutTrace.legal start env s j -> span env s j i a b -> last (sta env s j i) a j k p ->
 StqStaReg.sent (fst (s k)) p StqStaReg.size = LoadHistory.funct3 x ->
 StqStaWitness.width_path env s j (qid s j i) x.
Proof.
 intros L B [X [W R]] E. destruct (address_hit _ _ _ _ _ _ _ _ _ L B X W) as (_&[G U]&_).
 unfold StqStaWitness.width_path. pose proof (unchanged _ _ _ _ _ _ B) as F.
 unfold sta in W,R.
 assert (A:forall t,(S k<t<=j)%nat ->
    StqStaWitness.width_path env s t (qid s j i) x).
 { intro t. induction t as [|t IH];intro Y;[lia|].
   unfold StqStaWitness.width_path. cbn [StqStaWitness.latest]. split;[apply F;lia|].
   destruct (Nat.eq_dec t (S k)) as [->|N].
   - rewrite W. cbn [StqStaWitness.carries]. rewrite G,U. exact (conj eq_refl E).
   - rewrite (R t ltac:(lia)). apply IH;lia. }
 apply A;lia.
Qed.
Definition compatible (s:nat->IFF) k p w v :=
 flag_of (fst (s (S k))) (StqDataSource.rmw (StqDataStage.tag (StqDataSelect.lane p)))=false /\
 StqFastMixed.coherent s k p w v.
Lemma data start env s j i a b k p w v :
 DutTrace.legal start env s j -> span env s j i a b -> last (std s j i) a j k p ->
 compatible s k p w v -> StqFastCombined.writer env s j (qid s j i) w v.
Proof.
 intros L B [X [W R]] [Z E]. destruct (data_hit _ _ _ _ _ _ _ _ _ L B X W) as (_&[G U]&_).
 pose proof (unchanged _ _ _ _ _ _ B) as F. unfold std in W,R.
 assert (A:forall t,(S k<t<=j)%nat -> StqFastCombined.writer env s t (qid s j i) w v).
 { intro t. induction t as [|t IH];intro Y;[lia|].
   cbn [StqFastCombined.writer]. split;[apply F;lia|].
   destruct (Nat.eq_dec t (S k)) as [->|N].
   - rewrite W. split;[exact Z|]. cbn [StqFastCombined.issued]. rewrite G,U. exact (conj eq_refl E).
   - rewrite (R t ltac:(lia)). apply IH;lia. }
 apply A;lia.
Qed.
Definition response env (s:nat->IFF) j i t :=
 StqStaResult.returned env s t (qid s j i).
Definition translated env s j i k :=
 exists r,(S k<=r<j)%nat /\
 response env s j i r=Some (LoadAddress.address (fst (s (S j)))) /\
 forall t,(r<t<j)%nat -> response env s j i t=None.
Lemma address env s j i a b k p :
 span env s j i a b -> last (sta env s j i) a j k p ->
 translated env s j i k -> StqStaOrigin.address_ok env s j (qid s j i).
Proof.
 intros B [X [W R]] (r&Y&A&M). right.
 pose proof (unchanged _ _ _ _ _ _ B) as F. unfold sta in R. unfold response in A,M.
 assert (P:forall t,(r<t<=j)%nat ->
  StqStaResult.pa env s t (qid s j i)=LoadAddress.address (fst (s (S j))) mod 2^32).
 { intro t. induction t as [|t IH];intro T;[lia|].
   unfold StqStaResult.pa. cbn [StqStaHistory.follow].
   unfold StqStaResult.put at 1. rewrite (F t ltac:(lia)).
   destruct (Nat.eq_dec t r) as [->|N].
   - rewrite A. reflexivity.
   - rewrite (M t ltac:(lia)),(R t ltac:(lia)). apply IH;lia. }
 rewrite (P j ltac:(lia)). unfold StqStaResult.returned in A.
 destruct (StqStaResult.grant _ _) as [h|];[|discriminate]. destruct (flag_of _ _);[|discriminate].
 injection A as Z. rewrite <- Z,Z.mod_mod by lia. reflexivity.
Qed.
End StqFastTypeQBPayloadRoutes.
