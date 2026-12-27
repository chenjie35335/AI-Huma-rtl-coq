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
Module StqFastTypeQRReady.
Import StqFastTypeQRInventory StqFastTypeQBalance StqFastTypeQOwned.
Definition status env (s:nat->IFF) j :=
 (forall t,(0<t<=j)%nat -> DutTrace.signal (env t) reset_n_id 1 1 -> total (fst (s t))) /\
 (forall t,(0<t<j)%nat -> DutTrace.signal (env t) reset_n_id 1 1 -> flag (fst (s t)) 89879=false ->
 StqFastTypeQBranch.sound (fst (s t)) /\ StqFastTypeQFront.residents (fst (s t))).
Lemma prepare start env s j i :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 RobHistory.redirects env s j -> StqFastTypeQPlain.no_atomic s j ->
 status env s j -> paid env s j -> StqFastTypeQLaunch.ready env s j i.
Proof.
 intros L E R N [U V] P h D X a b Q W q.
 pose proof (proj1 (proj1 Q)) as A. pose proof (proj1 (proj2 (proj1 Q))) as C.
 destruct (C a ltac:(lia)) as [R0 [F _]].
 pose proof (DutEdge.previous _ _ _ _ L) as O.
 pose proof (StqFastTypeQREdge.positive _ _ _ a (WbRobRetained.prefix _ _ _ _ a O ltac:(lia)) R0) as J.
 pose proof (allocation _ _ _ _ _ _ _ _ L E R N D Q P (U a ltac:(lia) R0)) as M.
 split;[exact M|]. split.
 - intros t T. destruct (C t ltac:(lia)) as [RT [FT _]]. exact (proj1 (V t ltac:(lia) RT FT)).
 - split;[|exact (proj2 (V a ltac:(lia) R0 F))].
   assert (K:Npc.ty (fst (s j)) h=6).
   { apply (StqFastTypeQOpClass.simple _ _ _ _ _ _ L E R N D).
     rewrite (StqFastTypeQOpClass.retired _ _ _ _ _ _ _ _ L E D Q),X,W. reflexivity. }
   assert (B:forall t,(a<=t<j)%nat -> valid s j h t q ->
      StqFastTypeQFree.delta (fst (s t)) q<StqFastTypeQStep.kept (fst (s t))).
   { intros t T Y. destruct (C t T) as [RT [FT G]].
     pose proof (WbRobRetained.prefix _ _ _ _ (S t) O ltac:(lia)) as H.
     assert (RT1:DutTrace.signal (env (S t)) reset_n_id 1 1).
     { destruct (Nat.eq_dec (S t) j) as [->|Z0];[exact (proj1 (proj2 E))|exact (proj1 (C (S t) ltac:(lia)))]. }
     apply (StqFastTypeQRKeep.protect _ _ _ _ _ _ _ H RT (proj2 T) Y (U (S t) ltac:(lia) RT1)).
     rewrite (backlog _ _ _ _ _ _ _ _ L E R N D Q P (S t) ltac:(lia)).
     apply (StqFastTypeQRKeep.strict _ _ (proj1 (RobCapacity.on_trace _ _ _ _ H)) G).
     rewrite (StqFastTypeQBranch.stored _ _ _ _ _ _ _ (S t) O Q ltac:(lia) (proj1 G)). exact K. }
   intros t T st _. unfold st. apply B;[exact T|]. destruct T as [D0 T].
   induction D0 as [|t D0 IH].
   + exact (baseline _ _ _ _ _ _ _ O A (proj1 (proj2 (proj2 Q))) W M).
   + destruct (C t ltac:(lia)) as [RT [FT _]].
     pose proof (IH ltac:(lia)) as Y.
     exact (StqFastTypeQBalance.advance _ _ _ j h t q (WbRobRetained.prefix _ _ _ _ (S t) O ltac:(lia))
       RT ltac:(lia) Y FT (fun _=>B t ltac:(lia) Y)).
Qed.
Theorem derived start env s j :
 DutTrace.legal start env s j -> RobHistory.redirects env s j -> StqFastTypeQPlain.no_atomic s j ->
 status env s j -> paid env s j.
Proof.
 induction j as [|j IH];intros L R N [U V] t T RT RT1 F;[lia|].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 assert (R0:RobHistory.redirects env s j) by (intros x M;apply R;lia).
 assert (N0:StqFastTypeQPlain.no_atomic s j) by (intros x y M;apply N;lia).
 assert (V0:status env s j) by (split;intros x M;[apply U|apply V];lia).
 pose proof (IH P R0 N0 V0) as A.
 destruct (Nat.eq_dec t j) as [->|D];[|exact (A t ltac:(lia) RT RT1 F)].
 apply (StqFastTypeQRCursor.retired _ _ _ _ L RT RT1 R0 N0). intros i E.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 exact (StqFastTypeQLaunch.owned _ _ _ _ _ L E R0 (RobSurvival.no_interrupt _ _ H F) N0
  (prepare _ _ _ _ _ L E R0 N0 V0 A)).
Qed.
Theorem ordinary start env s j i :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 RobHistory.redirects env s j -> LdEnable.trap (fst (s j))=false ->
 StqProtocol.stores (LoadHistory.key (MatchReplay.dispatched s j i))=true ->
 StqFastTypeQNoA.rv32im s j -> status env s j -> SqNextPermit.contract s j i.
Proof.
 intros L E R T S0 A B. pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P A) as N.
 exact (StqFastTypeQLaunch.ordinary _ _ _ _ _ L E R T S0 N
    (prepare _ _ _ _ _ L E R N B (derived _ _ _ _ P R N B))).
Qed.
End StqFastTypeQRReady.
