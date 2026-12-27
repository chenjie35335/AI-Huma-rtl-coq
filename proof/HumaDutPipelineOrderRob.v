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

From Huma Require Import HumaDutNpcDeepTagLabel HumaDutStqFastTypeQBUnited HumaDutStqFastTypeQBYounger
 HumaDutStqFastTypeQBOrder HumaDutStqFastTypeQRAge HumaDutStqFastTypeQRing HumaDutStqFastTypeQREdge
 HumaDutRobDoneCapacity HumaDutRobDoneOccupancy HumaDutNpcDeepMaskBase HumaDutNpcDeepMaskFeedback
 HumaDutNpcDeepMaskAge HumaDutNpcDeepMaskHistory HumaDutNpcDeepMaskPins.

From Huma Require Import HumaDutNpcDeepTagOrder HumaDutStqFastTypeQBDispatchOrder HumaDutMatchPipeEdge HumaDutNpcDeepLifeWindow HumaDutPipelineResident HumaDutWbRobGeneration HumaDutRobDoneRoom HumaDutStqFastTypeQRRepair.
Module PipelineOrderRob.
Import StqFastTypeQRing StqFastTypeQBBirth.
Theorem before init env s j n t m a t' m' a' :
 DutTrace.legal init env s (S j) ->
 WbRobGeneration.origin env s (S j) n t m ->
 MatchPipeEdge.rename_time env s (S t)=Some a ->
 flag (fst (s j)) 236994=true ->
 WbRobGeneration.origin env s j (slot (fst(s j))) t' m' ->
 MatchPipeEdge.rename_time env s (S t')=Some a' ->
 (a<a' \/ (a=a' /\ m<=m'))%nat.
Proof.
 intros L O A F O' A'.
 pose proof (proj1 (proj1 O)) as T.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 pose proof (proj1 (StqFastTypeQRRepair.repair d (fst(s j)) H F (StqFastTypeQBBirth.excludes _ _ H F))) as B.
 assert (U:(S t<j)%nat).
 { destruct (Nat.eq_dec (S t) j) as [E|E];[|lia].
   pose proof (proj1 (proj2 O)) as I. rewrite E in I.
   pose proof (proj1 (RobEnqueue.position d _ H m I)) as R.
   pose proof (RobRoom.recovered d _ H B). lia. }
 assert (D:WbRobGeneration.origin env s j n t m).
 { exact (conj (NpcDeepTagOrder.previous _ _ _ _ _ (proj1 O) U) (proj2 O)). }
 destruct (Nat.eq_dec n (slot (fst(s j)))) as [E|E].
 { subst n. destruct (WbRobGeneration.unique _ _ _ _ _ _ _ _ _ P D O') as [-> ->].
   rewrite A in A'. inversion A'. lia. }
 destruct (WbRobGeneration.held _ _ _ _ _ _ D) as (_&N&_&x&X&Q).
 pose proof (PipelineResident.generation _ _ _ _ _ _ _ L O j ltac:(lia) x X Q) as R.
 rewrite B in R.
 assert (V:RobCapacity.valid (fst(s j))) by (destruct j;[lia|exact (proj1 (RobCapacity.on_trace _ _ _ _ P))]).
 unfold RobCapacity.valid in V.
 assert (G:age (fst(s j)) n=x).
 { unfold age. rewrite <-Q. unfold RobProgress.address. rewrite Zminus_mod_idemp_l by lia.
   replace (RobCursor.head (fst(s j))+x-RobCursor.head (fst(s j))) with x by lia.
   apply Z.mod_small. lia. }
 destruct (PhysicalPc.get d _ H 236996 7 849 1024 ltac:(vm_compute;auto)) as [Y _].
 fold (RobRecover.redirect (fst(s j))) in Y. change (0<=RobRecover.redirect (fst(s j))<128) in Y.
 assert (K:age (fst(s j)) (slot (fst(s j)))=RobRecover.offset (fst(s j))).
 { unfold slot,age. rewrite Z2Nat.id by lia. reflexivity. }
 assert (J:x<>RobRecover.offset (fst(s j))).
 { intro Z. apply E. rewrite Z in Q. unfold RobProgress.address,RobRecover.offset in Q.
   rewrite Z.add_mod_idemp_r in Q by lia.
   replace (RobCursor.head (fst(s j))+(RobRecover.redirect (fst(s j))-RobCursor.head (fst(s j)))) with (RobRecover.redirect (fst(s j))) in Q by lia.
   rewrite Z.mod_small in Q by lia. unfold slot. rewrite Q,Nat2Z.id. reflexivity. }
 pose proof (NpcDeepTagOrder.ordered init env s j n (slot (fst(s j))) (S t) m (S t') m' P D O' ltac:(lia)) as Older.
 pose proof (proj1 (proj1 O')) as T'.
 pose proof (proj1 (StqFastTypeQBDispatchOrder.ordered init env s j (S t) m (S t') m' a a' P ltac:(lia) ltac:(lia) (proj1(proj2 D)) (proj1(proj2 O')) A A') Older) as W.
 unfold StqFastTypeQBOrder.younger in W. lia.
Qed.
End PipelineOrderRob.
