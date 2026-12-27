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
From Huma Require Import HumaDutGprPermitTree.
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchReplay HumaDutGprPermitEval
 HumaDutMatchPath HumaDutMatchMux HumaDutGprCommit HumaDutWb.
From Huma Require Import HumaDutGprPermitFlow HumaDutGprPermitPins HumaDutGprPermit
 HumaDutMatchRoutes HumaDutGprOriginLink HumaDutReclaim HumaDutArbKill HumaDutCsrIrq.
Import GprPermitTree GprPermitFast GprPermitEval.
From Huma Require Import HumaDutGprPositiveMask.
From Huma Require Import HumaDutGprPositivePins.
From Huma Require Import HumaDutGprPositiveBit.
From Huma Require Import HumaDutGprPositiveOp.
From Huma Require Import HumaDutGprPositiveFields.
From Huma Require Import HumaDutGprPositiveFlow HumaDutStqFastTypeFault.
From Huma Require Import HumaDutGprPositiveReplay HumaDutGprAddr HumaDutRdPlan HumaDutRdLookup
 HumaDutRdDecode HumaDutNoWrite HumaDutUpper HumaDutResultRd HumaDutLoadDecode HumaDutUValue.
From Huma Require Import HumaDutGprPositiveLookup HumaDutGprOriginCommit HumaDutFetchLine
 HumaDutExLoadReplay HumaDutChecker HumaDutCapture0.
From Huma Require Import HumaDutGprPositiveAddress HumaDutStqFastTypePf HumaDutCsrEvent HumaDutGprSplit
 HumaDutGprData HumaDutGprTrace HumaDutRobMask.
From Huma Require Import HumaDutGprPositive HumaDutStqFastTypeRetire HumaDutLdEnable
 HumaDutLdStep HumaDutRdStep HumaDutExDivRoute HumaDutWbRobExplain HumaDutWbRobExecution
 HumaDutWbRobTransition HumaDutWbRobLoadFire HumaDutWbRobFall HumaDutWbRobNonzero
 HumaDutWbRobExclusive HumaDutWbRobPacket HumaDutWbRobCommit HumaDutWbRob
 HumaDutArbIssue HumaDutArbExec HumaDutArbInteger HumaDutArbProducer HumaDutArbKill.
From Huma Require Import HumaDutStq HumaDutStqUpdate HumaDutStqWrite HumaDutRobDoneTally
 HumaDutNpcDeepPickCount HumaDutNpcDeepPickCompare HumaDutNpcDeepPickSelect HumaDutNpcDeepIqRoute HumaDutRobDoneOffers.
From Huma Require Import HumaDutNpcDeepBackLeast HumaDutNpcDeepPickOneHot HumaDutNpcDeepIqHistory HumaDutNpcDeepIqLayout HumaDutRobDoneExecute.
From Huma Require Import HumaDutNpcDeepBackGrant HumaDutNpcDeepIqStage.
From Huma Require Import HumaDutNpcDeepBackReady HumaDutNpcDeepBackFf HumaDutNpcDeepBackRead HumaDutMatchPipeEdge HumaDutRobDoneHead HumaDutNpcDeepLaunch HumaDutNpcNextOrigin.
From Huma Require Import HumaDutNpcDeepPickOrder HumaDutNpcDeepPickExclusive HumaDutNpcDeepIqActive HumaDutNpcDeepPickSelect HumaDutNpcDeepPickRequest HumaDutRobDoneSend.
From Huma Require Import HumaDutNpcDeepBackActive HumaDutNpcDeepPickAssignment.
From Huma Require Import HumaDutNpcDeepBackId HumaDutNpcDeepBackKeep HumaDutNpcDeepBackHistory HumaDutNpcDeepBackDispatch HumaDutNpcDeepIqRead HumaDutNpcDeepIqWrite HumaDutNpcDeepIqTree HumaDutGprOpIqPacket HumaDutRobDoneDispatch HumaDutRobDoneIssueData.
From Huma Require Import HumaDutNpcDeepPickOneHot HumaDutGprIqMask HumaDutMatchFtqLogic.
From Huma Require Import HumaDutNpcDeepTagFf HumaDutStqFastTypeQBClear HumaDutStqFastTypeQBDispatch HumaDutStqFastTypeQBOr HumaDutStqFastTypeQBMatrix HumaDutStqFastTypeQBTrace HumaDutExLoadBits.
From Huma Require Import HumaDutNpcDeepTagStep HumaDutStqFastTypeQBTagReplay HumaDutStqFastTypeQBTagPort HumaDutNpcDeepEpochUnique HumaDutNpcDeepLifeGiven HumaDutNpcDeepPickCapacity HumaDutWbRobEnqueue.
From Huma Require Import HumaDutNpcDeepTagPort HumaDutNpcDeepLifeRow.
From Huma Require Import HumaDutNpcDeepTagBits HumaDutNpcDeepRelay HumaDutRobDoneIssue HumaDutRobDoneExecute HumaDutInput HumaDutRetire.
From Huma Require Import HumaDutNpcDeepTagRelay HumaDutNpcDeepTagHeld HumaDutNpcDeepJointLaunch HumaDutNpcDeepJointAlive HumaDutNpcDeepJointAll HumaDutNpcDeepJointBlock HumaDutNpcDeepJointWait HumaDutNpcDeepJointRedirect HumaDutNpcDeepEpochEarlier HumaDutNpcDeepLifeWait HumaDutNpcDeepLifeWindow HumaDutNpcDeepPickUnique HumaDutNpcDeepBackTag HumaDutRobDoneHistory HumaDutRobDoneRecovery HumaDutRobDoneLaunch HumaDutRobDoneRedirect HumaDutRobDonePacket HumaDutRobDoneWinner HumaDutRobDonePhysical HumaDutWbRobEdge HumaDutRobDoneProgress HumaDutStqFastTypeQBBirth HumaDutStqFastTypeQRProof HumaDutStqFastTypeQPlain HumaDutStqFastTypeQRRepair HumaDutStqFastTypeQBGrantAt.
From Huma Require Import HumaDutNpcDeepTagClaim HumaDutArbBus HumaDutRobDoneCursor HumaDutRobDoneHead.
From Huma Require Import HumaDutNpcDeepTagWinner.
From Huma Require Import HumaDutNpcDeepTagEdge.

From Huma Require Import HumaDutNpcDeepJalRecWinner HumaDutNpcDeepJalRecRelay HumaDutNpcDeepJalPath
 HumaDutNpcDeepIqPull HumaDutNpcDeepLifeAllocate HumaDutNpcDeepLifeRow HumaDutNpcDeepBackRead
 HumaDutNpcDeepInverse HumaDutNpcDeepPickAssignment HumaDutNpcDeepPickCapacity HumaDutNpcDeepPickCount
 HumaDutNpcDeepPickOrder HumaDutNpcDeepPickRequest HumaDutNpcDeepPickOneHot HumaDutNpcDeepPickCompare
 HumaDutNpcDeepEpochUnique HumaDutNpcDeepFlow HumaDutStqFastTypeQBPositive HumaDutStqFastTypeLink
 HumaDutNpcDeepPorts HumaDutNpcDeepIndex HumaDutNpcDeepIqHistory HumaDutMatchExtract.

From Huma Require Import HumaDutNpcDeepJalRecPath.

From Huma Require Import HumaDutNpcDeepJalRecRoute HumaDutNpcDeepJalIbSelected HumaDutNpcDeepJalIbEntry
 HumaDutNpcDeepJalIbOrigin HumaDutNpcDeepJalIbQueue HumaDutNpcDeepJalIbUnique HumaDutNpcDeepJalIbAgeOrigin
 HumaDutNpcDeepJalIbAgeCapacity HumaDutNpcDeepJalIbAgeCover HumaDutNpcDeepJalIbAgeDistance
 HumaDutNpcDeepBundle HumaDutNpcDeepVector HumaDutMatchDecodeBus HumaDutMatchReplay HumaDutMatchPipeEdge
 HumaDutMatchLatch HumaDutMatchFront HumaDutStqFastTypeQBOrigin HumaDutWbRobGeneration HumaDutNpcDeepJalIqOrigin.
Import MatchFront NpcDeepJalIqOrigin MatchPipeEdge NpcDeepJalIbAgeCapacity.
Module NpcDeepJalRecFetch.
Import NpcDeepJalPath NpcDeepJalIbOrigin.
Lemma address init env s t m a h i: DutTrace.legal init env s (S t) ->
 RobEnqueue.active (cycle s (S t)) m ->
 NpcDeepLifeGiven.branch (cycle s (S t)) m ->
 rename_time env s (S t)=Some a ->
 NpcDeepJalIbQueue.origin s a m=Some (h,i) ->
 NpcDeepJalRecRoute.dispatch s (S t) m=ftq (cycle s h).
Proof.
 intros L E B A O. pose proof (proj1 E) as M.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 assert (Br:NpcDeepInverse.branch (StqFastTypeLink.kind (packet s t m))=true).
 { change (NpcDeepInverse.branch (StqFastTypeQBPositive.ty (fst(s(S t))) m)=true) in B.
   rewrite <- (assigned _ _ _ H M),(NpcDeepFlow.latchR _ _ _ _ _ NpcDeepFlow.Kind L M) in B. exact B. }
 pose proof (proj1 (NpcDeepBundle.sent _ _ _ _ _ P M Br)) as Y.
 change (NpcDeepVector.legal (fst (fst (MatchLatch.packet (packet s t m))) mod 128)) in Y.
 pose proof (MatchPipeEdge.replay _ _ _ _ _ P M) as D.
 change (MatchLatch.packet (packet s t m)=packet_at s m (rename_time env s (S t))) in D.
 rewrite A in D. change (MatchLatch.packet (packet s t m)=MatchDecodeBus.queued (cycle s a) m) in D.
 pose proof (renamed_before _ _ _ _ A) as R.
 destruct (NpcDeepJalIbQueue.recovered _ _ _ a _ _ _ (WbRobRetained.prefix _ _ _ _ a L ltac:(lia)) M O)
   as (T&I&F).
 rewrite F in D. unfold NpcDeepJalIbQueue.send in D.
 assert (Z:word (cycle s h) (NpcDeepJalIbSelected.port i)<>0).
 { intro X. rewrite X in D. rewrite D in Y. destruct Y as [Y|[Y|Y]];discriminate. }
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ h L ltac:(lia))) as [e G].
 destruct (NpcDeepJalIbSelected.nonzero _ _ _ G I (NpcDeepJalIbUnique.onehot _ _ _ G I) Z) as [l Sel].
 destruct (NpcDeepJalIbSelected.selected _ _ _ _ G I Sel) as (_&V&W&C).
 pose proof (eq_trans D C) as X. unfold MatchLatch.packet,NpcDeepJalIbEntry.triple in X.
 injection X as _ K _. exact K.
Qed.
End NpcDeepJalRecFetch.
