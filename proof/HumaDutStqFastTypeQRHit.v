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
 HumaDutReclaim HumaDutCsrIrq HumaDutSqNextPins HumaDutLoadAddress HumaDutArbBus HumaDutStqTrace
 HumaDutReadRoute.
From Huma Require Import HumaDutSqCursor HumaDutStqUpdate HumaDutSqNextCert HumaDutStqDataForward HumaDutArbMarks HumaDutStqDataPath HumaDutRobDoneTally.
Import Stq StqWrite.
From Huma Require Import HumaDutNpcNextGates HumaDutNpcNextExpect HumaDutNpcNextCarry
 HumaDutNpcNextTable HumaDutNpcNextPort HumaDutWbRobCommit HumaDutSqNextWb HumaDutSqNextFields
 HumaDutSqNextEntries HumaDutRobDoneProgress.
From Huma Require Import HumaDutStqCommit HumaDutNpc HumaDutLdEnable HumaDutSqNextGeneration.

From Huma Require Import HumaDutLdOwnerClass HumaDutRobDoneOffers.

From Huma Require Import HumaDutStqFastTypeQFree HumaDutMemReadyStore HumaDutMemReadyRing.


From Huma Require Import HumaDutStqArray.



From Huma Require Import HumaDutRobDoneDispatch.
From Huma Require Import HumaDutRobDoneSend.

From Huma Require HumaStoreChecker.

From Huma Require Import HumaDutSqNextWbPins HumaDutStqArray HumaDutStqRead HumaDutSqWbd HumaDutReadTree.



From Huma Require Import HumaDutRobDoneRecovery HumaDutRobDoneCapacity.
From Huma Require Import HumaDutNpcNextPacket HumaDutNpcDeepLaunch HumaDutNpcDeepRelay
 HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextDispatch.

From Huma Require Import HumaDutRobDoneStep HumaDutRobDoneOrigin HumaDutRobDoneSpan
 HumaDutRobDoneOccupancy HumaDutSqPrefix.
From Huma Require Import HumaDutWbRobIngress.

From Huma Require Import HumaDutStqFastTypeQCredit HumaStore HumaDutSqGates.
From Huma Require Import HumaDutRobDoneSurvival.
From Huma Require Import HumaDutStqFastTypeQFree.



From Huma Require Import HumaDutRobDoneGrant.
From Huma Require Import HumaDutIrqWindow.


Module StqFastTypeQRHit.
Import StqFastTypeQCredit StqFastTypeQFree SqGates.
Lemma accept d st i : observed d st -> (i<8)%nat ->
 accept_i st i=StqCommit.rob_store st i && before st (S i).
Proof.
 intros H I. unfold accept_i. rewrite (SqPrefix.matching d st H i I),SqPrefix.group.
 unfold HumaStore.cm_match. rewrite <-andb_assoc,(andb_comm (before st i)). reflexivity.
Qed.
Lemma tally d st i : observed d st -> (i<=8)%nat -> before st i=true ->
 RobTally.tally (accept_i st) i=SqCursor.count st i.
Proof.
 intros H I. induction i as [|i IH];intro A;[reflexivity|].
 pose proof A as B. rewrite SqPrefix.group in B. apply andb_true_iff in B.
 cbn [RobTally.tally]. rewrite IH by (try lia;exact (proj1 B)). rewrite SqCursor.rank,(accept d st i H ltac:(lia)),A,andb_true_r. reflexivity.
Qed.
Lemma acknowledged d st i : observed d st -> (i<8)%nat -> accept_i st i=true ->
 SqWbd.wbd st (SqCursor.position st i)=true /\ RobTally.tally (accept_i st) i=SqCursor.count st i.
Proof.
 intros H I X. rewrite (accept d st i H I),SqPrefix.group in X.
 apply andb_true_iff in X as [S X]. rewrite S in X. apply andb_true_iff in X as [P X].
 split;[|exact (tally d st i H ltac:(lia) P)].
 cbn [negb orb] in X. unfold complete,aligned in X. rewrite andb_true_iff,Z.eqb_eq in X. now rewrite <- (proj2 X).
Qed.
Theorem not_paid d st q :
 observed d st -> 0<=q<64 -> SqWbd.wbd st q=false ->
 SqCursor.committed st<=delta st q -> SqCursor.committed st+gain st<=delta st q.
Proof.
 intros H Q W D. destruct (Z_le_gt_dec (SqCursor.committed st+gain st) (delta st q)) as [Y|Y];[exact Y|].
 exfalso. destruct (RobEnqueue.onto (accept_i st) 8%nat (delta st q-SqCursor.committed st)
     ltac:(unfold gain in *;lia)) as (i&I&A&T).
 destruct (acknowledged _ _ _ H I A) as [M X].
 unfold SqCursor.position,SqCursor.start in M. rewrite HumaStore.cursor_n_st in M. fold (SqCursor.count st i) in M.
 replace (SqCursor.committed st+SqCursor.count st i) with (delta st q) in M by lia.
 unfold HumaStore.ptr,delta in M. rewrite Z.add_mod_idemp_r in M by lia. replace (SqCursor.head st+(q-SqCursor.head st)) with q in M by lia. rewrite Z.mod_small in M by lia. congruence.
Qed.
End StqFastTypeQRHit.
