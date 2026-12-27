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
From Huma Require Import HumaDutStqFastTypeQBCpAge HumaDutStqFastTypeQRReady HumaDutStqFastTypeQRAll HumaDutStqFastTypeQRWindow.
From Huma Require Import HumaDutStqFastTypeQBCpQueue HumaDutStqFastTypeQRHit HumaDutStqFastTypeQRFlush HumaDutStqFastTypeQRShift HumaDutStqFastTypeQRKeep.
From Huma Require Import HumaDutStqFastTypeQBCpPaid HumaDutStqFastTypeQBCpFlush HumaDutStqFastTypeQBNowEdge HumaDutStqFastTypeQBSiblings.
From Huma Require Import HumaDutStqFastTypeQBPaidBirth HumaDutStqFastTypeQBalance HumaDutStqFastTypeQOwned HumaDutStqFastTypeQWalk HumaDutStqFastTypeQOpClass HumaDutStqFastTypeQRInventory HumaDutStqFastTypeQIssue HumaDutStqFastTypeQExact HumaDutStqFastTypeQCredit.
From Huma Require Import HumaDutStqFastTypeQBPaidCommit HumaDutStqFastTypeQBPaidBit HumaDutStqFastTypeQBReleaseEvent HumaDutStqFastTypeQBReleaseSpan HumaDutNpcDeepLifeGiven HumaDutNpcDeepTagHeld HumaDutStqFastTypeQBTagReplay HumaDutStqFastTypeQBReleasePins HumaDutStqFastTypeQBReleaseSrc HumaDutNpcDeepTagRelay HumaDutStqFastTypeQBPositive.
From Huma Require Import HumaDutStqFastTypeQBPaidOrder HumaDutStqFastTypeQBReleaseControl HumaDutNpcDeepTagUnited HumaDutStqFastTypeQBCpControl HumaDutStqFastTypeQBCpQueue HumaDutNpcDeepJalFront.
From Huma Require Import HumaDutStqFastTypeQBPaidResolve HumaDutRobDoneRetention HumaDutRobDoneAllocation HumaDutRobDoneBank HumaDutRobDoneProgress HumaDutRobDonePhysical HumaDutRobDoneHistory HumaDutStqFastTypeQLink HumaDutNpcDeepLifeWait HumaDutNpcDeepLifeWindow HumaDutNpcDeepTagOrder HumaDutStqFastTypeQRAge HumaDutStqFastTypeQBCpAge HumaDutRobDoneIndex HumaDutCsrIrq.
From Huma Require Import HumaDutStqFastTypeQBPaidResident HumaDutRobDoneGrant HumaDutReadRoute HumaDutNpcDeepLifeWait HumaDutNpcDeepLifeWindow.
From Huma Require Import HumaDutStqFastTypeQBPaidWindow HumaDutNpcDeepEpochEarlier HumaDutNpcDeepTagClaim HumaDutNpcDeepTagMarked HumaDutNpcDeepJointAlive HumaDutNpcDeepJointAll HumaDutNpcDeepJointLaunch HumaDutNpcNextPort HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcDeepLifeGiven HumaDutWbRobEnqueue.
From Huma Require Import HumaDutStqFastTypeQBPaidSeen HumaDutNpcDeepLifeAllocate HumaDutNpcDeepLifeCarry HumaDutNpcDeepJointKind HumaDutNpcDeepJointSilent HumaDutNpcNextDispatch HumaDutNpcNextPending HumaDutNpcNextExpect HumaDutWbRobEdge.
From Huma Require Import HumaDutStqFastTypeQBPaidPending .
From Huma Require Import HumaDutStqFastTypeQBPaidDeferred .
From Huma Require Import HumaDutStqFastTypeQBPaidControl HumaDutStqFastTypeQBRestorePrior HumaDutStqFastTypeQBUnited HumaDutRobDoneRecovery HumaDutNpcDeepLifeWait.
From Huma Require Import HumaDutStqFastTypeQBRestoreOwner .
From Huma Require Import HumaDutStqFastTypeQBRestoreControl HumaDutStqFastTypeQBPipeOrder HumaDutNpcDeepLifeGiven.
From Huma Require Import HumaDutStqFastTypeQBPipeHistory HumaDutStqFastTypeQBPipeType HumaDutStqFastTypeQBPositive HumaDutStqFastTypeQBSelection HumaDutStqFastTypeQBDecodeTag HumaDutStqFastTypeQBDecodePort HumaDutMatchPath HumaDutNpcNextExpect HumaDutWbRobEnqueue.
From Huma Require Import HumaDutStqFastTypeQBPipeControl HumaDutStqFastTypeQBPaidResident HumaDutStqFastTypeNormal HumaDutStqDataPort0 HumaDutStqDataMatch HumaDutStqDataHit HumaDutStqFastTypeQBPaidCommit.
From Huma Require Import HumaDutNpcDeepGate HumaDutStqStaReg HumaDutStqStaStage HumaDutStqStaFields HumaDutStqStaRows HumaDutStqDataRows HumaDutStqDataSelect HumaDutStqDataHistory HumaDutStqDataSource HumaDutStqDataIssue HumaDutStqDataStage HumaDutStqStaHistory HumaDutStqStaWitness HumaDutStqFastCombined HumaDutStqFastMixed.
From Huma Require Import HumaDutStqStaOrigin HumaDutStqStaResult HumaDutStqProtocol HumaDutStqDataVersion HumaDutLoadHistory HumaDutLoadAddress.
From Huma Require Import HumaDutSqNextPins HumaDutSqNextControl HumaDutStqStaMux HumaDutStqUpdate HumaDutStqTrace.
From Huma Require Import HumaDutStqFastTypeQBPayloadPins.
From Huma Require Import HumaDutStqFastTypeQBPayloadValid.
From Huma Require Import HumaDutStqFastTypeQPendingCheck HumaDutStqFastTypeQPendingTools HumaDutStqFastTypeQPendingOne HumaDutSqNextWb HumaDutSqNextWbPins HumaDutStqStaTrMux HumaDutStqRead.
From Huma Require Import HumaDutStqFastTypeQBPayloadMore HumaDutReadTree.
From Huma Require Import HumaDutStqFastTypeQBPayloadFault HumaDutReadTree.
Module StqFastTypeQBPayloadPending.

Import StqUpdate SqNextPins StqFastTypeQPendingCheck StqFastTypeQBPayloadValid StqFastTypeQBPayloadMore
 StqFastTypeQPendingTools StqFastTypeQBPayloadFault.
Local Opaque ports all port_at route route_list line saved SqNextWbPins.route.
Lemma empty d st q :
 observed d st -> Bus.routed d st -> 0<=q<64 -> miss st q=false -> pending st q=false ->
 available st q 3=false -> flag_of st (std (port_at q))=false ->
 flag st (id (SqNextWbPins.b5 (SqNextWbPins.route q)))=false.
Proof.
 intros H RT Q Miss P Empty Off.
 destruct (StqFastTypeQPendingCheck.checked _ Q) as (D0&D1&D2&D3&D4&D5&D6&D7&D8&D9&D10&D11&D12).
 destruct (StqFastTypeQPendingCheck.cert _ Q) as (A&B&C&D&F&G&J&K&M&Y).
 destruct (StqFastTypeQBPayloadMore.valid _ Q) as (_&V&_&_&_&E1&E2&E3&E4).
 destruct (StqFastTypeQBPayloadPins.valid _ Q) as (_&Z&_&E).
 destruct (StqUpdate.valid _ Q) as (_&_&_&_&R&_).
 pose proof (SqNextControl.old_bit _ _ H _ _ _ Z) as Z0.
 unfold available in Empty. rewrite Empty in Z0.
 pose proof (flagbit _ _ H _ R) as W. rewrite Off in W.
 pose proof (gate_or _ _ H _ _ _ _ _ _ _ E Z0 W) as W1.
 pose proof (Stq.conjunction _ _ H _ _ _ _ _ E1 W1 (flagbit _ _ H _ G)) as W2.
 pose proof (Stq.conjunction _ _ H _ _ _ _ _ E3 W (SqNextControl.old_bit _ _ H _ _ _ V)) as W3.
 pose proof (SqNextControl.sample d st H SqNextWbPins.go 64 q ltac:(vm_compute;auto) Q ltac:(lia)) as S0.
 pose proof (invert d st H _ _ (SqNextWb.completed st q) D10 (proj2 S0)) as W0.
 pose proof (gate_and _ _ H _ _ _ _ _ (pending st q) _ D9 (SqNextWb.old _ _ H _ _ _ Y) W0) as U.
 rewrite P in U.
 pose proof (invert _ _ H _ _ _ E4 U) as W4.
 pose proof (Stq.conjunction _ _ H _ _ _ _ _ E2 W3 W4) as W5.
 pose proof (invert _ _ H _ _ _ D12 (notified _ _ H _ Q)) as X.
 pose proof (Stq.conjunction _ _ H _ _ _ _ _ D7 W2 X) as G2.
 pose proof (Stq.conjunction _ _ H _ _ _ _ _ D11 W5 X) as G3.
 pose proof (gate_or _ _ H _ _ _ _ _ _ _ D8 U G3) as Base.
 pose proof (disabled _ _ H _ _ _ D6 G2 Base) as V2.
 pose proof (flagbit _ _ H _ B) as Side.
 pose proof (flagbit _ _ H _ A) as Top. unfold miss in Miss. rewrite Miss in Top.
 apply (ReadRoute.bit_value d st).
 pose proof (guarded _ _ H _ _ _ _ _ _ RT B D M D4 D5 V2 Base) as Z1.
 exact (proj2 (LoadLogic.mux _ _ H _ _ _ 1 _ _ _ _ _ 0 D0 ltac:(lia) Top
      (full d st H _ 1 ltac:(lia) C) (ReadTree.good_bit _ _ _ false Z1))).
Qed.
Lemma required start env s j q :
 DutTrace.legal start env s j -> (0<j)%nat -> 0<=q<64 ->
 pending (fst (s j)) q=true -> fault (fst (s j)) q=false -> available (fst (s j)) q 3=true.
Proof.
 induction j as [|j IH];intros L J Q N F;[lia|].
 pose proof (DutEdge.previous _ _ _ _ L) as O.
 rewrite (StqFastTypeQPendingOne.next _ _ _ _ _ L Q),andb_true_iff in N. destruct N as [R W].
 unfold SqNextWb.live in R. rewrite andb_true_iff, negb_true_iff in R. destruct R as [P Y].
 assert (K:(0<j)%nat).
 { destruct j as [|j];[|lia].
   exact (False_rect _ (Bool.diff_true_false (eq_trans (eq_sym P) (SqNextGeneration.reset0 _ _ _ O)))). }
 rewrite (proj1 (StqFastTypeQBPayloadFault.step _ _ _ _ _ L Q)) in F.
 unfold StqFastTypeQBPayloadFault.set in F. rewrite Y,orb_false_iff in F.
 rewrite (proj2 (StqFastTypeQBPayloadValid.step _ _ _ _ _ L Q)). unfold more. rewrite Y.
 destruct (pending (fst (s j)) q) eqn:Prev;[rewrite (IH O K Q eq_refl (proj2 F));reflexivity|].
 destruct (available _ _ _) eqn:Av;[reflexivity|].
 destruct (flag_of _ _) eqn:Z0;[reflexivity|].
 destruct (DutInput.at_edge _ _ _ _ O) as [d [H [A B]]].
 assert (R:routed d (fst (s j))).
 { intros f p n U. unfold input_at in U.
   destruct (row_at inputs p n) as [[k w b a e]|] eqn:D;[|contradiction].
   destruct a;[contradiction|]. change (k=f) in U. subst f.
   destruct (B _ _ _ D) as [v [_ V]]. eexists. exact (eq_trans (A _ _ _ D) V). }

 rewrite (empty _ _ _ H R Q (proj1 F) Prev Av Z0) in W. discriminate.
Qed.
End StqFastTypeQBPayloadPending.
