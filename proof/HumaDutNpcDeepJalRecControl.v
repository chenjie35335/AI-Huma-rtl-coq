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

From Huma Require Import HumaDutNpcDeepJointNext HumaDutNpcDeepJalRecFetch HumaDutNpcDeepJalRecOrder
 HumaDutPipelineOrderRob HumaDutNpcDeepJalIbAgeGeneration HumaDutNpcDeepJalIbAgeLive HumaDutNpcDeepJalIbAgeTail
 HumaDutNpcDeepJalIbAgeNext HumaDutNpcDeepJalIbAgeLedger HumaDutNpcDeepJalIbAgeGate HumaDutNpcDeepJalIbAgeSpace
 HumaDutStqFastTypeQREdge HumaDutStqFastTypeQBSpan HumaDutFrontTail HumaDutNpcDeepLifeWindow.

From Huma Require Import HumaDutNpcDeepJalRecSource.
Import NpcDeepJalRecSource NpcDeepJalIbAgeLedger NpcDeepJalIbAgeTail NpcDeepJalIbAgeSpace.

From Huma Require Import HumaDutNpcDeepJalRecInterval.
Import NpcDeepJalRecInterval.

From Huma Require Import HumaDutNpcDeepJalRecCount HumaDutNpcDeepJalIbAgeGuard HumaDutNpcDeepJalIbAgeSupply
 HumaDutNpcDeepJalIbAgeStock HumaDutNpcDeepJalIbAgeRestart HumaDutNpcDeepJalIbAgeBound.
Import NpcDeepJalRecCount NpcDeepJalIbAgeGuard NpcDeepJalIbAgeSupply.
Module NpcDeepJalRecControl.
Definition balance s h t m v:=0<=older s h v \/ reserved s h t m \/ enough s h t m.
Definition stable env s k t m:=
 forall a h i,rename_time env s (S t)=Some a -> NpcDeepJalIbQueue.origin s a m=Some (h,i) ->
 forall v,(a<v<k)%nat -> 64<NpcDeepJalIbAgeRestart.span s h (S a) v+alloc (cycle s v) ->
 balance s h t m v.
Lemma previous env s k t m:NpcDeepJalIbAgeStock.stable env s k t m -> stable env s k t m.
Proof. intros G a h i A O v V M. exact (proj1 (G a h i A O v V M)). Qed.
Theorem reduce init env s k n t m :
 DutTrace.legal init env s k -> protocol env s k -> WbRobGeneration.origin env s k n t m ->
 stable env s k t m -> NpcDeepJalIbAgeStock.stable env s k t m.
Proof.
 intros L C O G a h i A I v V M. split;[exact (G a h i A I v V M)|].
 intros x X _.
 assert (S0:source env s k h) by (exists n,t,m,a,i;auto).
 pose proof (proj1 (proj1 O)) as T.
 destruct (NpcDeepJalIbAgeOrigin.available _ _ _ _ _ _
  (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) (proj1 (proj2 O)) A)
  as (h'&i'&I'&B&_).
 rewrite I in I'. inversion I';subst h' i'.
 pose proof (NpcDeepJalIbOrigin.renamed_before _ _ _ _ A).
 exact (proj1 (positive init env s k L C h (covered _ _ _ _ _ L C S0) (S x) ltac:(lia))).
Qed.
Theorem origin init env s k n t m :
 DutTrace.legal init env s k -> protocol env s k -> WbRobGeneration.origin env s k n t m ->
 stable env s k t m -> NpcDeepJalIbAgeBound.stable env s k t m.
Proof. intros L C O G. exact (NpcDeepJalIbAgeStock.origin _ _ _ _ _ _ _ L O (reduce _ _ _ _ _ _ _ L C O G)). Qed.
End NpcDeepJalRecControl.
