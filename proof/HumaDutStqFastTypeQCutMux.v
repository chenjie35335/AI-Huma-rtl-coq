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
From Huma Require Import HumaDutStqFastTypeQLink HumaDutNpcNextGates HumaDutNpcNextExpect
 HumaDutNpcNextCarry HumaDutNpcNextTable HumaDutNpcNextPort HumaDutWbRobCommit HumaDutSqNextWb
 HumaDutSqNextFields HumaDutSqNextEntries HumaDutStqFastTypeQEdge HumaDutRobDoneProgress.
From Huma Require Import HumaDutStqFastTypeQGrant HumaDutStqFastTypeQCursor HumaDutStqFastTypeQRank
 HumaDutStqFastTypeQSend HumaDutStqCommit HumaDutNpc HumaDutLdEnable HumaDutSqNextGeneration.
From Huma Require Import HumaDutStqFastTypeQOpEdge HumaDutStqFastTypeQOpLink.
From Huma Require Import HumaDutLdOwnerClass HumaDutRobDoneOffers.

From Huma Require Import HumaDutStqFastTypeQFree HumaDutMemReadyStore HumaDutMemReadyRing.


From Huma Require Import HumaDutStqArray HumaDutStqFastTypeQExact.
From Huma Require Import HumaDutStqFastTypeQIdLayout.
From Huma Require Import HumaDutStqFastTypeQIdentity HumaDutStqFastTypeQPins.
From Huma Require Import HumaDutStqFastTypeQIdCert HumaDutStqFastTypeQHit HumaDutStqFastTypeQReverse.
From Huma Require Import HumaDutStqFastTypeQOwners HumaDutRobDoneDispatch.
From Huma Require Import HumaDutStqFastTypeQRoom HumaDutRobDoneSend.
From Huma Require Import HumaDutStqFastTypeQIdMatrix.
From Huma Require HumaStoreChecker.

From Huma Require Import HumaDutSqNextWbPins HumaDutStqArray HumaDutStqRead HumaDutSqWbd HumaDutReadTree.
From Huma Require Import HumaDutStqFastTypeQPendingCheck.

From Huma Require Import HumaDutStqFastTypeQWbPort HumaDutStqFastTypeQPulse HumaDutStqFastTypeQPeek
 HumaDutStqFastTypeQValid.
From Huma Require Import HumaDutRobDoneRecovery HumaDutRobDoneCapacity.
From Huma Require Import HumaDutNpcNextPacket HumaDutNpcDeepLaunch HumaDutNpcDeepRelay
 HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextDispatch.

From Huma Require Import HumaDutStqFastTypeLink HumaDutRobDoneStep HumaDutRobDoneOrigin
 HumaDutRobDoneSpan HumaDutRobDoneOccupancy HumaDutSqPrefix.
From Huma Require Import HumaDutWbRobIngress.

From Huma Require Import HumaDutStqFastTypeQCredit HumaStore HumaDutSqGates.
From Huma Require Import HumaDutRobDoneSurvival.
From Huma Require Import HumaDutStqFastTypeQStep HumaDutStqFastTypeQFree.

From Huma Require Import HumaDutStqFastTypeQClamp HumaDutStqFastTypeQPop HumaDutStqFastTypeQCursor.

From Huma Require Import HumaDutRobDoneGrant.
From Huma Require Import HumaDutIrqWindow.

From Huma Require Import HumaDutStqFastTypeQIdentity.
From Huma Require Import HumaDutStqFastTypeQRHit.



From Huma Require Import HumaDutStqFastTypeQCutPrefix HumaDutRobDoneRoom.
From Huma Require Import HumaDutStqFastTypeQCutClamp HumaDutStqFastTypeQCutRotate.
From Huma Require Import HumaDutStqFastTypeQCutWires HumaDutStqFastTypeQCutPath.
Module StqFastTypeQCutMux.
Import StqFastTypeQCutWires StqFastTypeQCutPath.
Local Opaque gates route StqFastTypeQPins.array.
Definition hit st p:=negb (Z.land (word st (StqArray.base p)) (word st 165934) =? 0).
Lemma link i : (i<64)%nat -> ReadZero.id (payload i)=id (m (Z.of_nat i) 8).
Proof. intro I. do 64 (destruct i;[reflexivity|]);lia. Qed.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Hypothesis F:flag st 236994=true.
Lemma stopped i : (i<8)%nat -> RobTally.take st i=false.
Proof.
 intro I. destruct (RobTally.take st i) eqn:T;[|reflexivity].
 pose proof (proj2 (proj1 (RobOffers.eligible _ _ H _ I T))). congruence.
Qed.
Lemma quiet : StqFastTypeQCursor.total st=0.
Proof.
 rewrite (StqFastTypeQExact.number _ _ H). unfold StqFastTypeQExact.issued.
 enough (X:forall n,(n<=8)%nat -> RobTally.tally (StqFastTypeQExact.accepted st) n=0) by (apply X;lia).
 intro n. induction n as [|n IH];intro B;[reflexivity|].
 cbn [RobTally.tally]. rewrite IH by lia. unfold StqFastTypeQExact.accepted. rewrite stopped by lia. reflexivity.
Qed.
Variable q:Z.
Hypothesis Q:0<=q<64.
Lemma off i : (i<8)%nat -> flag_of st (fst (StqFastTypeQPins.ports q i))=false.
Proof.
 intro I. destruct (StqFastTypeQPins.valid_at _ Q) as [D C].
 destruct (flag_of st (fst (StqFastTypeQPins.ports q i))) eqn:X;[|reflexivity].
 assert (Y:SqNextControl.fresh st q=true) by
  exact (StqFastTypeQHit.any _ _ H (fun j=>fst (StqFastTypeQPins.ports q j)) _ i
   (fun j J=>StqFastTypeQHit.width _ _ (proj1 (C j J))) D I X).
 destruct (proj1 (StqFastTypeQExact.every _ _ H q Q) Y) as [k [[[K W] _] _]].
 rewrite stopped in W by lia. discriminate.
Qed.
Theorem held i : (i<=8)%nat -> word st (id (m q i))=word st (StqArray.base q).
Proof.
 destruct (StqFastTypeQCutWires.checked q Q) as [Y A]. induction i as [|i IH];intro I;[now rewrite Y|].
 pose proof (A i ltac:(lia)) as D.
 assert (U:StqUpdate.member (row_at cells) (m q i) 32).
 { destruct i;[apply shape;assumption|]. unfold StqUpdate.member. rewrite (A i ltac:(lia)). split;reflexivity. }
 pose proof (flagbit d st H _ (StqFastTypeQHit.width _ _ (proj1 (proj2 (StqFastTypeQPins.valid_at q Q) i ltac:(lia))))) as T.
 rewrite off in T by lia. rewrite <-IH by lia.
 exact (Stq.result _ _ H _ _ _ _ D (proj2 (LoadLogic.mux _ _ H _ _ _ _ _ _ _ false _ _ D ltac:(lia) T
   (StqWrite.full _ _ H _ 32 ltac:(lia) (proj2 (StqFastTypeQIdCert.pins i ltac:(lia))))
   (StqWrite.full _ _ H _ 32 ltac:(lia) U)))).
Qed.
Lemma at_slot : Z.testbit (ArbBus.val st StqFastTypeQCutRotate.bank) q=hit st q.
Proof.
 pose proof (conflict d st (Z.to_nat q) H ltac:(lia)) as X. rewrite link,Z2Nat.id,held in X by lia. exact X.
Qed.
End Logic.
Definition position st k:=(k+SqCursor.head st) mod 64.
Theorem corresponds d st k : observed d st -> flag st 236994=true -> 0<=k<64 ->
 Z.testbit (word st 117450) k=hit st (position st k).
Proof.
 intros H F K. rewrite (StqFastTypeQCutRotate.rotate d st H _ K). apply (at_slot d st H F).
 apply Z.mod_pos_bound. lia.
Qed.
End StqFastTypeQCutMux.
