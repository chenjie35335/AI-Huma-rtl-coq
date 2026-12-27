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
Module StqFastTypeQBPaidResolve.
Import StqFastTypeQBTrace StqFastTypeQBBirth StqFastTypeQBOrder MatchPipeEdge MatchDecodeBus
 StqFastTypeQBOrigin StqFastTypeQBTime StqFastTypeQBPrefix StqFastTypeQBChronology
 StqFastTypeQBCpPaid StqFastTypeQRReady StqFastTypeQRInventory StqFastTypeQBPaidBirth
 StqFastTypeQOwned StqFastTypeQCredit StqFastTypeQBPaidCommit StqFastTypeQBPaidOrder.
Definition precedence env (s:nat->IFF) j :=
 forall i a m t,(i<8)%nat -> accept_i (fst (s j)) i=true ->
 packet env s j i a m -> rename_time env s a=Some t ->
 forall r b k,0<k<32 -> younger r b t m -> allocation env s r b k -> spans env s r t k ->
 sent env s j r b.
Lemma order start env s j :
 DutTrace.legal start env s (S j) -> trace env s j -> status env s j ->
 DutTrace.signal (env j) reset_n_id 1 1 -> DutTrace.signal (env (S j)) reset_n_id 1 1 ->
 precedence env s j -> payment (fst (s j)).
Proof.
 intros L T B P R Y i I M k K.
 destruct (released _ _ _) eqn:X;[|reflexivity]. exfalso.
 unfold released in X. rewrite andb_true_iff,negb_true_iff in X. destruct X as [X C].
 pose proof (DutEdge.previous _ _ _ _ L) as J.
 destruct (at_commit _ _ _ _ _ L T B P R I M) as (Q&a&m&A&U).
 destruct U as [U1 [U2 U3]].
 assert (Live:MemReadyStore.live (fst (s j)) (SqCursor.position (fst (s j)) i)=true).
 { destruct j;[lia|]. exact (proj1 (proj2 (U3 j ltac:(lia)))). }
 destruct (history _ _ _ _ _ k J T ltac:(lia) P Q Live ltac:(lia)) as (u&b&G&D).
 destruct (StqFastTypeQBCpFlush.identify _ _ _ _ _ a m u b J Q (conj U1 (conj U2 U3)) G) as [Eu Eb]. subst u b.
 pose proof (MatchPath.earlier _ _ _ _ a J ltac:(lia)) as JA.
 destruct (dispatch _ _ _ _ _ JA ltac:(lia) (proj1 U2)) as (t&V&E&On&H).
 apply D in X.
 destruct (proj1 (StqFastTypeQBChronology.tagged _ _ _ _ a m k t J ltac:(lia) (proj1 U2) ltac:(lia) V) X) as [W V0].
 pose proof (MatchPath.earlier _ _ _ _ t J ltac:(lia)) as JT.
 assert (T0:(0<t)%nat) by (destruct t;[rewrite (begin_reset _ _ _ _ JT) in On;discriminate|lia]).
 destruct (grant _ _ _ _ _ _ JT T0 On (proj1 (proj1 U2)) H K W) as (r&b&O&F&Z).
 destruct (before _ _ _ _ _ _ _ J K F (Y i a m t I M A V r b k K O F Z)) as [x [D0 D1]].
 destruct (Nat.lt_trichotomy x t) as [L0|[L0|L0]].
 - rewrite (proj1 (proj2 (proj2 (proj2 (Z x ltac:(lia)))))) in D1. discriminate.
 - rewrite (V0 x ltac:(lia)) in D1. discriminate.
 - destruct (Nat.eq_dec x j) as [->|Z0];[congruence|rewrite (V0 x ltac:(lia)) in D1;discriminate].
Qed.
Definition local env s j:=NpcDeepJalFront.fetch s j /\ forall x,(S x<j)%nat ->
 DutTrace.signal (env x) reset_n_id 1 1 -> DutTrace.signal (env (S x)) reset_n_id 1 1 ->
 precedence env s x.
Theorem reduce start env s j : DutTrace.legal start env s j ->
 StqFastTypeQPlain.no_atomic s j -> local env s j -> StqFastTypeQBReleaseControl.local env s j.
Proof.
 induction j as [|j IH];intros L N [F A];split;[exact F|intros x X;lia|exact F|].
 pose proof (DutEdge.previous _ _ _ _ L) as J.
 assert (N0:StqFastTypeQPlain.no_atomic s j) by (intros x y M;apply N;lia).
 assert (B0:local env s j) by (split;[intros k l t m K;apply F;lia|intros x Y;apply A;lia]).
 pose proof (IH J N0 B0) as B.
 intros x X P R. destruct (Nat.eq_dec (S x) j) as [Eq|Z];[|exact (proj2 B x ltac:(lia) P R)].
 subst j. pose proof (DutEdge.previous _ _ _ _ J) as O.
 pose proof (StqFastTypeQBReleaseControl.pending _ _ _ _ J N0 B) as U.
 destruct (NpcDeepTagUnited.shared _ _ _ _ J N0 U) as (D&Q&_).
 assert (Nx:StqFastTypeQPlain.no_atomic s x) by (intros q i H;apply N;lia).
 assert (Dx:RobHistory.redirects env s x) by (intros q H;apply D;lia).
 pose proof (StqFastTypeQRAll.conserved _ _ _ _ O Dx Nx
   (proj1 (StqFastTypeQRProof.maintained _ _ _ _ O Dx Nx ltac:(intros q H;apply Q;lia)))) as W.
 exact (order _ _ _ _ J (conj (proj1 W) (conj (derived _ _ _ _ O Dx Nx W) (conj Dx Nx))) W P R (A x X P R)).
Qed.
End StqFastTypeQBPaidResolve.
