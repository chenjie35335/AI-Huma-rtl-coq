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
From Huma Require Import HumaDutStqFastTypeQBCpAge HumaDutStqFastTypeQBReleaseLive HumaDutStqFastTypeQBUnited HumaDutRobDoneCapacity.
From Huma Require Import HumaDutStqFastTypeQBReleaseSpan HumaDutStqFastTypeQBReleaseEvent HumaDutNpcDeepEpochUnique HumaDutNpcDeepPickAssignment HumaDutNpcDeepLifeGiven HumaDutNpcDeepJointAlive HumaDutNpcDeepJointLaunch HumaDutNpcDeepJointAll HumaDutRobDoneIssueData HumaDutNpcDeepTagQueue HumaDutStqFastTypeQBTagReplay.
From Huma Require Import HumaDutStqFastTypeQBReleaseQuiet HumaDutNpcDeepTagLabel HumaDutNpcDeepTagEdge HumaDutNpcDeepTagClaim HumaDutNpcDeepJointRedirect HumaDutNpcDeepLifeWindow HumaDutWbRobRetained HumaDutRobDoneIssue HumaDutRobDoneExecute HumaDutRobDonePacket HumaDutRobDoneRecovery HumaDutStqFastTypeQBCpControl HumaDutNpcDeepTagUnited.
Module StqFastTypeQBReleasePath.
Import WbRobRetained NpcDeepJointAlive StqFastTypeQBBirth.
Lemma origin init env s k a b l n :
 DutTrace.legal init env s (S(S k)) ->
 windows env s k -> NpcDeepJointAll.recovery s k ->
 DutTrace.signal (env (S k)) reset_n_id 1 1 ->
 RobExecute.candidate (fst(s(S k))) l=true ->
 n=Z.to_nat (word (fst(s(S k))) (RobIssue.feedback l)) ->
 branch env s (S(S k)) n a b ->
 exists t, a=S t /\ NpcDeepPickAssignment.path s t b k l.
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
Lemma path start env s j a b :
 DutTrace.legal start env s j -> windows env s j ->
 (forall p,(p<j)%nat -> NpcDeepJointLaunch.repair s p) ->
 flag (fst(s j)) 236994=true -> branch env s j (slot (fst(s j))) a b ->
 exists k t l,j=S(S k) /\ a=S t /\ NpcDeepPickAssignment.path s t b k l.
Proof.
 intros L W R F B. pose proof (proj1 (proj1 B)) as Bound.
 destruct j as [|j];[lia|].
 destruct (NpcDeepTagEdge.recover _ _ _ _ L F) as (P&V&T&K).
 destruct j as [|k].
 { destruct L as (q & ins & outs & rows & _ & _ & _ & _ & _ & Z & _).
   discriminate (Retire.unique _ _ _ _ _ P Z). }
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 assert (A:exists l, RobExecute.candidate (fst(s(S k))) l=true /\
   RobPacket.target (fst(s(S k)))=word (fst(s(S k))) (RobIssue.feedback l)).
 { destruct (RobPacket.chosen _ _ H V) as [[C Y]|[C Y]];[exists false|exists true];exact (conj C Y). }
 destruct A as [l [C Y]].
 destruct (origin start env s k a b l (slot (fst(s(S(S k))))) L
   ltac:(intros p Q;apply W;lia) ltac:(intros p Q;apply R;lia) P C
   ltac:(unfold slot;rewrite T,Y;reflexivity) B) as [t [Z U]].
 exists k,t,l. exact (conj eq_refl (conj Z U)).
Qed.
Theorem quiet start env s j a b r :
 DutTrace.legal start env s j -> StqFastTypeQPlain.no_atomic s j ->
 StqFastTypeQBUnited.pending env s j -> flag (fst(s j)) 236994=true ->
 branch env s j (slot (fst(s j))) a b -> StqFastTypeQBPositive.ty (fst (s a)) b<>1 ->
 MatchPipeEdge.rename_time env s a=Some r ->
 StqFastTypeQBTime.quiet s (label (fst (s j))) r j.
Proof.
 intros L N B M G X R.
 destruct (NpcDeepTagUnited.shared _ _ _ _ L N B) as (D&Q&W&P).
 pose proof (proj2 (proj2 (NpcDeepTagUnited.maintained _ _ _ _ L N B))) as Gr.
 destruct (NpcDeepTagLabel.assigned _ _ _ _ _ _ L D N Q P M G) as [E A].
 destruct (path _ _ _ _ _ _ L W P M G) as (h&t&l&Z&Y&U). subst a.
 pose proof (proj1 (proj1 G)) as T. pose proof (proj1 (proj2 G)) as I.
 pose proof (MatchPath.earlier _ _ _ _ (S t) L ltac:(lia)) as LA.
 pose proof (StqFastTypeQBPositive.positive _ _ _ _ _ LA ltac:(lia) I A X) as K.
 rewrite E. exact (StqFastTypeQBReleaseQuiet.quiet_before _ _ _ _ L D Gr W h t b l _ r _ Z G A U R K
  (proj2 (StqFastTypeQBTagReplay.assigned _ _ _ _ _ _ _ LA (proj1 I) R K) eq_refl)).
Qed.
End StqFastTypeQBReleasePath.
