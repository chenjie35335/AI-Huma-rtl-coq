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
Module NpcDeepJalRecInterval.
Definition interval env s h j:=(h<j)%nat /\ alloc (cycle s h)=1 /\
 forall x,(h<=x<j)%nat -> NpcDeepLifeWindow.running env s x /\
 (flag (cycle s x) 236994=true ->
  exists g,(h<=g)%nat /\ source env s x g /\ word (cycle s x) 236993=ftq (cycle s g)).
Lemma origin_prefix env s j n t m k:WbRobGeneration.origin env s j n t m ->
 (S t<k<=j)%nat -> WbRobGeneration.origin env s k n t m.
Proof.
 intros [[T [W U]] E] K. split;[|exact E].
 split;[lia|]. split;[intros x X;apply W;lia|intros x X;apply U;lia].
Qed.
Theorem covered init env s j h:DutTrace.legal init env s j -> protocol env s j ->
 source env s j h -> interval env s h j.
Proof.
 intros L C (n&t&m&a&i&O&A&I).
 pose proof (proj1 (proj1 O)) as T. pose proof (proj1 (proj2 O)) as E.
 pose proof (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) as P.
 destruct (NpcDeepJalIbAgeCover.through_decode _ _ _ _ _ _ _ _ P E A I) as [(H&_&F&_) D].
 destruct (NpcDeepJalIbAgeOrigin.available _ _ _ _ _ _ P E A) as (h'&i'&I'&B&U).
 rewrite I in I'. inversion I';subst h' i'.
 pose proof (NpcDeepJalIbOrigin.renamed_before _ _ _ _ A) as R.
 split;[lia|]. split;[exact F|]. intros x X.
 destruct (Nat.lt_ge_cases x (S t)) as [J|J].
 - assert (W:NpcDeepJalIbAgeLive.running env s x=true) by
     (destruct (Nat.lt_ge_cases x a);[apply U|apply D];lia).
   apply andb_true_iff in W as [Z G]. apply negb_true_iff in G.
   destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ x L ltac:(lia))) as [d Y].
   destruct (NpcDeepJalIbAgeTail.normal d (cycle s x) Y G) as [M N].
   split;[exact (conj Z M)|congruence].
 - split.
   + exact (NpcDeepJalIbAgeGeneration.running _ _ _ _ _ (proj1 O) x ltac:(lia)).
   + exact (chosen init env s x h n t m a i (WbRobRetained.prefix _ _ _ _ (S x) L ltac:(lia))
       (NpcDeepJalRecSource.prefix env s j (S x) ltac:(lia) C)
       (origin_prefix env s j n t m (S x) O ltac:(lia)) A I).
Qed.
End NpcDeepJalRecInterval.
