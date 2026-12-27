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

Module NpcDeepJalRecSource.
Definition protocol env s j:=RobHistory.redirects env s j /\ NpcDeepJointNext.context env s j.
Lemma prefix env s j k:(k<=j)%nat -> protocol env s j -> protocol env s k.
Proof.
 intros T [D [W R]]. split;[intros x X;apply D;lia|].
 split;[intros x X;apply W;lia|intros x X;apply R;lia].
Qed.
Definition source env s j h:=exists n t m a i,WbRobGeneration.origin env s j n t m /\
 rename_time env s (S t)=Some a /\ NpcDeepJalIbQueue.origin s a m=Some(h,i).
Theorem chosen init env s j h n t m a i:DutTrace.legal init env s (S j) ->
 protocol env s (S j) ->
 WbRobGeneration.origin env s (S j) n t m ->
 rename_time env s (S t)=Some a -> NpcDeepJalIbQueue.origin s a m=Some (h,i) ->
 flag (cycle s j) 236994=true ->
 exists g,(h<=g)%nat /\ source env s j g /\ word (cycle s j) 236993=ftq (cycle s g).
Proof.
 intros L C O A I F.
 destruct (prefix env s (S j) j ltac:(lia) C) as [D W].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 pose proof (proj1 (proj1 O)) as T.
 pose proof (proj1 (proj1 (proj2 (proj1 O)) j ltac:(lia))) as Z.
 pose proof (proj1 C j ltac:(lia) Z (StqFastTypeQRRepair.repair d (cycle s j) H F
   (StqFastTypeQBBirth.excludes _ _ H F))) as V.
 pose proof (RobHistory.resident_source _ _ _ _ _ P ltac:(lia) D
   (proj1 (StqFastTypeQBBirth.physical d _ H V))) as Q.
 destruct (WbRobGeneration.source _ _ _ _ _ P Q) as (u&b&B).
 pose proof (proj1 (proj1 B)) as U. pose proof (proj1 (proj2 B)) as Y.
 pose proof (proj1 (proj2 O)) as E.
 destruct (NpcDeepJalRecRoute.assigned _ _ _ _ (S u) b P W F B) as [R Br].
 pose proof (WbRobRetained.prefix _ _ _ _ (S u) P ltac:(lia)) as Pu.
 pose proof (WbRobRetained.prefix _ _ _ _ (S t) P ltac:(lia)) as Pt.
 destruct (StqFastTypeQBOrigin.dispatch _ _ _ _ _ Pu ltac:(lia) Y) as (c&Bc&Jc&_&Vc).
 destruct (StqFastTypeQBOrigin.dispatch _ _ _ _ _ Pt ltac:(lia) E) as (a'&Aa&Ja&Za&Va).
 rewrite A in Aa. injection Aa as <-.
 assert (A0:(0<a)%nat) by (destruct a;[rewrite (begin_reset _ _ _ _ Pt) in Za;discriminate|lia]).
 destruct (NpcDeepJalIbAgeOrigin.available _ _ _ _ _ _ Pu Y Bc) as (g&q&G&_).
 pose proof (PipelineOrderRob.before _ _ _ _ _ _ _ _ _ _ _ L O A F B Bc) as K.
 exists g. split.
 - exact (NpcDeepJalRecOrder.ordered init env s a m h i c b g q
     (WbRobRetained.prefix _ _ _ _ c Pu ltac:(lia)) A0 (proj1 E) (proj1 Y) Va Vc I G K).
 - split.
   + exists (StqFastTypeQBBirth.slot (cycle s j)),u,b,c,q. exact (conj B (conj Bc G)).
   + exact (eq_trans R (NpcDeepJalRecFetch.address init env s u b c g q Pu Y Br Bc G)).
Qed.
End NpcDeepJalRecSource.
