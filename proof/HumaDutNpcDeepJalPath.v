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

From Huma Require Import HumaDutNpc HumaDutNpcNextBru HumaDutNpcNextCond HumaDutNpcNextPacket
 HumaDutNpcDeepIqBranch HumaDutNpcDeepDecision HumaDutNpcDeepFlow HumaDutNpcDeepSrcIssue
 HumaDutNpcDeepIqPayload HumaDutNpcDeepIqEdge HumaDutNpcDeepIqFf HumaDutStqFastTypeQBPositive
 HumaDutNpcDeepIqActive HumaDutNpcDeepEpochUnique HumaDutNpcDeepTagQueue.

From Huma Require Import HumaDutNpcDeepJalVerdict HumaDutNpcDeepIqPull HumaDutNpcDeepLifeAllocate
 HumaDutNpcDeepInverse HumaDutNpcDeepBundle HumaDutNpcDeepRaw HumaDutNpcDeepVector
 HumaDutNpcNextDirect HumaDutStqFastTypeLink HumaDutNpcDeepIndex HumaDutNpcDeepPorts.

From Huma Require Import HumaDutNpcDeepJalRelay HumaDutNpcDeepPickCompare.
Module NpcDeepJalPath.
Import NpcDeepIqHistory NpcDeepPickAssignment WbRobRetained NpcDeepRelay.
Definition packet (s:nat->IFF) t m:=word (fst(s t)) (MatchDecodeBus.in_key m).
Lemma assigned d st i : observed d st -> (i<8)%nat ->
 NpcDeepFlow.rb NpcDeepFlow.Kind st i=StqFastTypeQBPositive.ty st i.
Proof.
 intros H I. set (p:=MatchDispatch.f21 (WbRobEnqueue.lane i)).
 assert (T:proper 5 p /\ NpcDeepFlow.rb NpcDeepFlow.Kind st i=StqWrite.cut (pick st 5 p) 0 5).
 { unfold p. do 8 (destruct i;[split;[vm_compute;auto|reflexivity]|]);lia. }
 rewrite (proj2 T),StqWrite.cut_zero,(Z.mod_small _ _ (proj1 (good_tap d st H 5 p ltac:(lia) (proj1 T)))) by lia.
 reflexivity.
Qed.
Theorem decoded init env s t m k l :
 DutTrace.legal init env s k ->
 RobEnqueue.active (fst(s(S t))) m ->
 StqFastTypeQBPositive.ty (fst(s(S t))) m=1 ->
 path s t m k l -> flag (fst(s k)) (RobExecute.issued l)=true ->
 let st:=fst(s k) in let z:=packet s t m in let x:=GprOriginMatch.insn z in
 x mod 128=111 /\ NpcDeepLaunch.opcode st l=0 /\ src st l=false /\ imm st l=NpcNextDirect.offset_j x /\
 NpcDeepIndex.addr (NpcDeepPorts.issue l) st 6=MatchExtract.cut z 118 6 /\
 NpcDeepIndex.addr (NpcDeepPorts.issue l) st 3=MatchExtract.cut z 115 3.
Proof.
 intros L E Y (i&B&W&R) Iss st z x.
 pose proof (proj1 B) as T. pose proof (proj1 (proj2 B)) as I. pose proof (proj1 E) as M.
 pose proof (prefix _ _ _ _ (S t) L ltac:(lia)) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 destruct (Frame.at_edge _ _ _ _ L) as [e G].
 assert (Z:StqFastTypeLink.kind z=1).
 { rewrite <- (assigned _ _ _ H M),(NpcDeepFlow.latchR _ _ _ _ _ NpcDeepFlow.Kind P M) in Y. exact Y. }
 assert (F:NpcDeepLifeGiven.branch (fst(s(S t))) m).
 { unfold NpcDeepLifeGiven.branch. unfold StqFastTypeQBPositive.ty in Y. rewrite Y. reflexivity. }
 pose proof (NpcDeepEpochUnique.fire _ _ _ H M F) as A.
 pose proof (NpcDeepPickCapacity.fits _ _ H _ E A) as J.
 pose proof (proj1 (RobTally.range (NpcDeepPickRank.req (fst(s(S t)))) m)) as V.
 pose proof (NpcDeepPickRequest.selected _ _ H m _ E A J (eq_sym (Z2Nat.id _ V))) as O.
 assert (D:NpcDeepIqHistory.path s t m k l).
 { exists i,(port (fst(s(S t))) m). split;[exact B|]. split;[exact M|].
   exact (conj O (conj (NpcDeepPickOrder.selected _ _ H _ _ I J W)
    (NpcDeepPickOneHot.selected _ _ _ _ G (idxBound l) I R))). }
 pose proof (NpcDeepLifeRow.duration _ _ _ _ _ _ L B
  (NpcDeepBackRead.current _ _ l _ G I R)) as Run.
 assert (K:forall q,(S t<=q<k)%nat -> flag (fst(s q)) PhysicalGuard.running=true).
 { intros q Q. exact (NpcDeepLifeAllocate.enabled _ _ _ _ (prefix _ _ _ _ q L ltac:(lia)) (Run q Q)). }
 assert (Br:NpcDeepInverse.branch (StqFastTypeLink.kind z)=true) by (rewrite Z;reflexivity).
 destruct (NpcDeepIqPull.trace _ _ _ _ _ _ _ L K D Br) as (C&Im&_&Ft&Ln).
 pose proof (NpcDeepSrcIssue.trace _ _ _ _ _ _ _ L K D (or_introl Z)) as S0.
 fold (packet s t m) in C,S0. fold z in C,S0. rewrite Z in C,S0.
 destruct (NpcDeepBundle.sent _ _ _ _ _ (DutEdge.previous _ _ _ _ P) M Br) as (Op&Kind&Off&_).
 fold (packet s t m) in Op,Kind,Off. fold z in Op,Kind,Off. fold x in Op,Kind,Off. rewrite Z in Kind.
 assert (U:x mod 128=111) by (destruct Op as [Q|[Q|Q]];[rewrite Q in Kind;discriminate|rewrite Q in Kind;discriminate|exact Q]).
 split;[exact U|]. split.
 - unfold NpcDeepDecision.is_branch in C.
   destruct (NpcDeepLaunch.admitted _ _ _ G Iss) as [O0|O0];[exact O0|rewrite O0 in C;discriminate].
 - split;[exact S0|]. split;[|exact (conj Ft Ln)].
   unfold NpcDeepBundle.immediate in Off. rewrite U in Off. exact (eq_trans Im Off).
Qed.
End NpcDeepJalPath.
