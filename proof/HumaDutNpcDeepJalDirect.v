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

From Huma Require Import HumaDutNpcDeepJalRelay HumaDutNpcDeepJalPath HumaDutNpcDeepJalRead HumaDutNpcDeepJalFront
 HumaDutNpcDeepTagUnited.
Module NpcDeepJalDirect.
Import NpcDeepJalFront WbRobRetained NpcDeepJointAlive StqFastTypeQBBirth.
Lemma origin init env s k a b l n :
 DutTrace.legal init env s (S(S k)) ->
 windows env s k -> NpcDeepJointAll.recovery s k ->
 DutTrace.signal (env (S k)) reset_n_id 1 1 ->
 RobExecute.candidate (fst(s(S k))) l=true ->
 n=Z.to_nat (word (fst(s(S k))) (RobIssue.feedback l)) ->
 branch env s (S(S k)) n a b ->
 exists t,a=S t /\ NpcDeepPickAssignment.path s t b k l.
Proof.
 intros L W R P C D [[A [_ U]] V].
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 destruct (RobIssue.provenance _ _ _ _ _ K C) as (Power & I & E).
 rewrite E in D.
 destruct (NpcDeepTagClaim.issue _ _ _ _ _ K W R (NpcDeepJointRedirect.active env k Power) I)
   as (t&m&X&Br&Y&Z).
 rewrite <- D in X,Z.
 assert (N:(n<128)%nat).
 { unfold RobIssueData.source in D.
   pose proof (bitSlice_bounds 19 26 (word (fst(s k)) (RobIssueData.channel l))).
   change (0<=bitSlice (word (fst(s k)) (RobIssueData.channel l)) 19 26<128) in H. lia. }
 pose proof (NpcDeepTagClaim.live _ _ _ _ _ K W R P C) as Live. cbv zeta in Live. rewrite <- D in Live.
 pose proof (NpcDeepLifeWindow.occupied _ _ _ _ _ L ltac:(lia) Live N) as G.
 destruct Y as [i [B [M Q]]]. pose proof (proj1 B) as T.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ a L ltac:(lia))) as [d H].
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [e J].
 pose proof (proj1 (WbRobEnqueue.selected _ _ _ _ H N V)) as F.
 pose proof (proj1 (WbRobEnqueue.selected _ _ _ _ J N X)) as F0.
 assert (Eq:a=S t).
 { destruct (Nat.lt_trichotomy a (S t)) as [L1|[L1|L1]];[|exact L1|].
   - rewrite (U (S t) ltac:(lia)) in F0;discriminate.
   - destruct (Nat.eq_dec a (S k)) as [->|B0];[congruence|].
     rewrite (Z a ltac:(lia)) in F;discriminate. }
 subst a. pose proof (WbRobEnqueue.same _ _ _ _ _ J V X) as E0. subst b.

 exists t. split;[reflexivity|]. exists i. exact (conj B (conj M Q)).
Qed.
Theorem direct init env s j a b :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 StqFastTypeQBUnited.pending env s j -> fetch s (S j) ->
 flag (fst(s j)) 236994=true -> branch env s j (slot (fst(s j))) a b ->
 StqFastTypeQBPositive.ty (fst(s a)) b<>1.
Proof.
 intros L N B Y F G Ty.
 destruct (NpcDeepTagUnited.shared _ _ _ _ L N B) as (D&A&W&R).
 pose proof (proj1 (proj1 G)) as Bound.
 destruct j as [|j];[lia|].
 destruct (NpcDeepTagEdge.recover _ _ _ _ L F) as (P&V&T&K).
 destruct j as [|k].
 { destruct L as (q & ins & outs & rows & _ & _ & _ & _ & _ & Z & _).
   discriminate (Retire.unique _ _ _ _ _ P Z). }
 assert (X:forall l, RobExecute.candidate (fst(s(S k))) l=true ->
   RobPacket.target (fst(s(S k)))=word (fst(s(S k))) (RobIssue.feedback l) -> False).
 { intros l C Z.
   destruct (origin init env s k a b l (slot (fst(s(S(S k))))) L
     ltac:(intros p Q0;apply W;lia) ltac:(intros p Q0;apply R;lia) P C
     ltac:(unfold slot;rewrite T,Z;reflexivity) G) as (t&Eq&Path).
   subst a. pose proof (DutEdge.previous _ _ _ _ L) as L0. pose proof (proj1 (proj2 G)) as I.
   destruct (NpcDeepJalFront.issue _ _ _ _ _ _ _ L0 C I Path Ty) as [O Q].
   exact (Q (Y k l t b ltac:(lia) (proj2 (RobExecute.recent _ _ _ _ _ L0 C)) I Path O)). }
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (RobPacket.chosen _ _ H V) as [[C Z]|[C Z]].
 - exact (X false C Z).
 - exact (X true C Z).
Qed.
End NpcDeepJalDirect.
