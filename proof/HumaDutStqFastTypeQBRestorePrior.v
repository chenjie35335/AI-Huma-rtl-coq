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
From Huma Require Import HumaDutStqFastTypeQBReleaseQuiet HumaDutStqFastTypeQBRestoreRead HumaDutStqFastTypeQBCpOlder.
From Huma Require Import HumaDutStqFastTypeQBRestoreFresh HumaDutStqFastTypeQBCpAge HumaDutNpcDeepLifeWait.
Module StqFastTypeQBRestorePrior.
Import StqFastTypeQBBirth StqFastTypeQBOrder MatchPipeEdge MatchDecodeBus
 StqFastTypeQBOrigin StqFastTypeQBTime StqFastTypeQBPrefix StqFastTypeQBChronology
 StqFastTypeQBCpOlder StqFastTypeQBKeep StqFastTypeQBCpAge StqFastTypeQBUnited StqFastTypeQBReleaseSpan.
Lemma live start env s j n a b r k x :
 DutTrace.legal start env s j -> RobHistory.redirects env s j -> grants env s j ->
 branch env s j n a b -> rename_time env s a=Some r -> includes s r b k ->
 0<=k<32 -> (r<x<=j)%nat -> quiet s k r x -> now (fst (s x)) k=true.
Proof.
 intros L D G B R E K X V. destruct (proj1 B) as [A [C _]]. pose proof (proj1 (proj2 B)) as I.
 pose proof (MatchPath.earlier _ _ _ _ a L ltac:(lia)) as J.
 pose proof (StqFastTypeQREdge.positive _ _ _ _ J (proj1 (C a ltac:(lia)))) as A0.
 destruct (dispatch _ _ _ _ _ J A0 I) as (v&W&T&P&U). rewrite R in W. inversion W;subst v.
 pose proof (StqFastTypeQBSpan.dispatch_safe _ _ _ _ _ _ J A0 I R) as S0.
 pose proof (installed _ _ _ _ _ _ (MatchPath.earlier _ _ _ _ (S r) L ltac:(lia))
  (proj1 I) K P U (V r ltac:(lia)) E) as O.
 apply (persist _ _ _ x (S r) k (MatchPath.earlier _ _ _ _ x L ltac:(lia)) ltac:(lia) K O).
 - intros z Z;apply V;lia.
 - intros z Z On. split;[exact (power _ (running _ _ _ _ _ _ _ _ z L B R ltac:(lia)))|].
   destruct (Nat.lt_ge_cases z a) as [Y|Y].
   + destruct (S0 z ltac:(lia)) as [_ [F M]]. split;[exact F|rewrite M;discriminate].
   + exact (older start env s z a b r k (MatchPath.earlier _ _ _ _ z L ltac:(lia))
      ltac:(lia) K I R E ltac:(intros y Y1;apply V;lia)
      ltac:(intros y Y1;apply G;lia)
      ltac:(intros y Y1 _;exact (later_branch _ _ _ _ _ _ _ y L D B ltac:(lia))) On).
Qed.
Theorem excludes start env s j n a b r k x i :
 DutTrace.legal start env s j -> RobHistory.redirects env s j -> grants env s j ->
 branch env s j n a b -> rename_time env s a=Some r -> includes s r b k ->
 0<=k<32 -> (r<x<=j)%nat -> quiet s k r x -> (i<8)%nat -> tag (fst (s x)) i k=true -> False.
Proof.
 intros L D G B R E K X V I W. pose proof (live _ _ _ _ _ _ _ _ _ _ L D G B R E K X V) as N.
 destruct x;[lia|]. pose proof (MatchPath.earlier _ _ _ _ (S x) L ltac:(lia)) as J.
 destruct (Frame.at_edge _ _ _ _ J) as [d H].
 rewrite (StqFastTypeQBSlots.exclusive _ _ _ _ _ J K (StqFastTypeQBSelection.free_tag H _ _ I K W)) in N. discriminate.
Qed.
Theorem chronological start env s x c d a b r k :
 DutTrace.legal start env s x -> RobHistory.redirects env s x -> grants env s (S x) ->
 NpcDeepJointAlive.windows env s x -> flag (fst (s x)) 236994=true ->
 branch env s x (slot (fst (s x))) c d ->
 (a<x)%nat -> RobEnqueue.active (fst (s a)) b -> rename_time env s a=Some r ->
 0<k<32 -> tag (fst (s r)) b k=true ->
 StqFastTypeQBNow.checkpoint (fst (s x)) k=true -> ~younger c d a b.
Proof.
 intros L D G W M B A I R K T Cp Y.
 pose proof (proj1 (proj1 B)) as C. pose proof (proj1 (proj2 B)) as H.
 pose proof (MatchPath.earlier _ _ _ _ c L ltac:(lia)) as LC.
 pose proof (StqFastTypeQREdge.positive _ _ _ _ LC
    (proj1 (proj1 (proj2 (proj1 B)) c ltac:(lia)))) as C0.
 destruct (dispatch _ _ _ _ _ LC C0 H) as (v&V&V0&P&Z).
 pose proof (StqFastTypeQBTime.rename_bound _ _ _ _ R) as R0.
 apply (proj1 (StqFastTypeQBDispatchOrder.ordered _ _ _ _ c d a b v r L ltac:(lia) ltac:(lia) H I V R)) in Y.
 destruct (StqFastTypeQBRestoreRead.back start env s x c d v k L (G x ltac:(lia)) M B V K Cp) as [Q J].
 assert (E:includes s v d k /\ StqFastTypeQBClear.cleared (fst (s v)) k=false).
 { pose proof (MatchPath.earlier _ _ _ _ v L ltac:(lia)) as LV.
   destruct (Frame.at_edge _ _ _ _ LV) as [e U].
   assert (F:forall i,(i<8)%nat -> tag (fst (s v)) i k=true -> StqFastTypeQBClear.cleared (fst (s v)) k=false).
   { intros i I0 T0. exact (StqFastTypeQBRestoreFresh.fresh _ _ _ _ _ _ LV
      ltac:(intros q O;apply D;lia) ltac:(intros q O;apply G;lia) ltac:(intros q O;apply W;lia)
      (NpcDeepLifeWait.power _ _ _ _ LV P) I0 K T0). }
   destruct J as [J|J];[|exact (conj (or_intror J) (F _ (proj1 H) J))].
   apply (proj1 (prefix U _ k (proj1 H) ltac:(lia))) in J. destruct J as [[N F0]|[i [X F0]]].
   - exact (conj (or_introl (or_introl N)) F0).
   - pose proof (proj1 H). exact (conj (or_introl (or_intror (ex_intro _ i (conj X F0)))) (F i ltac:(lia) F0)). }
 destruct E as [E E0].
 destruct Y as [Y|[Y Y0]].
 - exact (excludes start env s x _ c d v k r b L D ltac:(intros q O;apply G;lia)
     B V E ltac:(lia) ltac:(lia)
     ltac:(intros q O;destruct (Nat.eq_dec q v) as [->|Z0];[exact E0|apply Q;lia]) (proj1 I) T).
 - subst v. destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ r L ltac:(lia))) as [e U].
   destruct E as [[N|[i [X F0]]]|F0].
   + assert (T0:(0<r)%nat) by (destruct r;[rewrite (begin_reset _ _ _ _ L) in P;discriminate|lia]).
     rewrite (proj1 (StqFastTypeQBGrantAt.grant start env s r b k
      (MatchPath.earlier _ _ _ _ r L ltac:(lia)) T0 (proj1 I) ltac:(lia) T)) in N. discriminate.
   + pose proof (proj1 H). pose proof (StqFastTypeQBSelection.unique U i b k ltac:(lia) (proj1 I) ltac:(lia) F0 T). lia.
   + pose proof (StqFastTypeQBSelection.unique U d b k (proj1 H) (proj1 I) ltac:(lia) F0 T). lia.
Qed.
End StqFastTypeQBRestorePrior.
