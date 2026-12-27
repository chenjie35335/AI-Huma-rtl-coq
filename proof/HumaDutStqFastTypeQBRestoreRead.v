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
From Huma Require Import HumaDutStqFastTypeQBCpStable HumaDutStqFastTypeQBCpWrite HumaDutStqFastTypeQBFire HumaDutExLoadBits.
From Huma Require Import HumaDutStqFastTypeQBRestoreSelect HumaDutStqFastTypeQBCpEnable HumaDutStqFastTypeQBCpEdge.
Module StqFastTypeQBRestoreRead.
Import StqFastTypeQBBirth StqFastTypeQBOrder MatchPipeEdge MatchDecodeBus
 StqFastTypeQBOrigin StqFastTypeQBTime StqFastTypeQBPrefix StqFastTypeQBChronology
 StqFastTypeQBCpRead StqFastTypeQBCpEdge StqFastTypeQBKeep StqFastTypeQBCpStable.
Lemma backward start env s q r j k :
 DutTrace.legal start env s q -> (r<=q)%nat -> (0<r)%nat -> (j<31)%nat -> 0<k<32 ->
 (forall x,(r<=x<q)%nat -> powered (env x)=true /\ now (fst (s x)) (Z.of_nat (S j))=true) ->
 saved (fst (s q)) j k=true -> saved (fst (s r)) j k=true /\ quiet s k r q.
Proof.
 intros L R Z J K. revert L. induction R as [|q R IH];intros L V S0.
 - split;[exact S0|intros z A;lia].
 - destruct (V q ltac:(lia)) as [P N].
   pose proof (DutEdge.previous _ _ _ _ L) as O.
   destruct (transition start env s q j k L P J ltac:(lia)) as [b [M E]].
   destruct b.
   + destruct (proj1 M eq_refl) as [i [I A]]. unfold StqFastTypeQBCpWrite.choose in A.
     apply andb_true_iff in A. destruct (Frame.at_edge _ _ _ _ O) as [d H].
     pose proof (StqFastTypeQBSelection.free_tag H i (Z.of_nat (S j)) I ltac:(lia) (proj1 A)) as Y.
     destruct q;[lia|]. rewrite (StqFastTypeQBSlots.exclusive _ _ _ _ (Z.of_nat (S j)) O ltac:(lia) Y) in N. discriminate.
   + rewrite E in S0. unfold retain in S0. rewrite (proj2 (Z.ltb_lt 0 k) (proj1 K)),andb_true_l,andb_true_iff,negb_true_iff in S0.
     destruct (IH O ltac:(intros x X;apply V;lia) (proj1 S0)) as [B C].
     split;[exact B|]. intros x X. destruct (Nat.eq_dec x q) as [->|D];[exact (proj2 S0)|apply C;lia].
Qed.
Theorem back start env s q a b r k :
 DutTrace.legal start env s q -> StqFastTypeQBGrantAt.issue env s q ->
 flag (fst (s q)) 236994=true -> branch env s q (slot (fst (s q))) a b ->
 rename_time env s a=Some r -> 0<k<32 -> StqFastTypeQBNow.checkpoint (fst (s q)) k=true ->
 quiet s k (S r) q /\ (mask_before (fst (s r)) b k=true \/ tag (fst (s r)) b k=true).
Proof.
 intros L Q M G R K Cp.
 destruct (proj1 G) as [A [F _]]. pose proof (proj1 (proj2 G)) as I.
 pose proof (MatchPath.earlier _ _ _ _ a L ltac:(lia)) as J.
 pose proof (StqFastTypeQREdge.positive _ _ _ _ J (proj1 (F a ltac:(lia)))) as A0.
 destruct (dispatch _ _ _ _ _ J A0 I) as (v&W&T&P&C). rewrite R in W. inversion W;subst v.
 destruct (resolve _ _ _ _ L Q M a b G r R C) as [[_ [_ [D O]]] _].
 pose proof (proj2 (D b (proj1 I)) eq_refl) as E.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 assert (Y:0<=label (fst (s q))<32) by exact (proj1 (PhysicalPc.get d _ H 236989 5 849 1017 ltac:(vm_compute;auto))).
 pose proof (MatchPath.earlier _ _ _ _ r L ltac:(lia)) as LR.
 destruct (Frame.at_edge _ _ _ _ LR) as [e U].
 assert (Z0:label (fst (s q))<>0).
 { pose proof (StqFastTypeQBSelection.free_tag U _ _ (proj1 I) Y E) as X.
   intros Z1. rewrite Z1 in X. destruct r;[rewrite (begin_reset _ _ _ _ L) in P;discriminate|].
   rewrite (StqFastTypeQBNonzero.reserved _ _ _ _ LR) in X. discriminate. }
 set (j:=Z.to_nat (label (fst (s q))-1)).
 assert (Lim:(j<31)%nat) by (unfold j;lia).
 assert (Lab:label (fst (s q))=Z.of_nat (S j)) by (unfold j;lia).
 rewrite Lab in E,O.
 pose proof (StqFastTypeQBRestoreSelect.picked _ _ j k H Lim Lab ltac:(lia) Cp) as S0.
 pose proof (StqFastTypeQBSpan.dispatch_safe _ _ _ _ _ _ J A0 I R) as S1.
 assert (V:forall u,(S r<=u<q)%nat -> powered (env u)=true /\ now (fst (s u)) (Z.of_nat (S j))=true).
 { intros u U0. split;[|apply O;lia]. destruct (Nat.lt_ge_cases u a).
   - exact (proj1 (S1 u ltac:(lia))).
   - exact (power _ (proj1 (F u ltac:(lia)))). }
 destruct (backward start env s q (S r) j k L ltac:(lia) ltac:(lia) Lim K V S0) as [B0 Z].
 split;[exact Z|].
 destruct (transition start env s r j k (MatchPath.earlier _ _ _ _ (S r) L ltac:(lia)) P Lim ltac:(lia)) as [g [A1 A2]].
 assert (Y0:StqFastTypeQBCpEnable.active (fst (s r)) j).
 { exists b. split;[exact (proj1 I)|]. unfold StqFastTypeQBCpWrite.choose,StqFastTypeQBFire.fire.
   destruct C as (Take&Flush&Kill&Valid). rewrite E,Take,Flush,Kill,Valid. reflexivity. }
 rewrite A2,(proj2 A1 Y0) in B0.
 destruct (StqFastTypeQBRestoreSelect.contribution _ _ _ _ B0) as [i [L0 [M0 B1]]].
 rewrite Lab in D. apply (proj1 (D i ltac:(lia))) in M0. subst i. exact B1.
Qed.
End StqFastTypeQBRestoreRead.
