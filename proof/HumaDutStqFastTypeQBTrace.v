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
Module StqFastTypeQBTrace.
Import StqFastTypeQBDispatch StqFastTypeQBClear StqFastTypeQRing StqFastTypeQRWindow
 StqFastTypeQRInventory StqFastTypeQStep StqFastTypeQFree StqFastTypeQCredit RobOccupancy StqFastTypeQBBirth.
Definition trace env (s:nat->IFF) j :=
 (forall t,(0<t<=j)%nat -> DutTrace.signal (env t) reset_n_id 1 1 -> total (fst (s t))) /\
 paid env s j /\ RobHistory.redirects env s j /\ StqFastTypeQPlain.no_atomic s j.
Definition generation env (s:nat->IFF) j p u i :=
 (0<u<j)%nat /\ StqFastTypeQExact.writer (fst (s u)) p i /\
 (forall t,(u<=t<j)%nat -> DutTrace.signal (env t) reset_n_id 1 1 /\
 MemReadyStore.live (fst (s (S t))) p=true /\
 ((u<t)%nat -> SqNextControl.fresh (fst (s t)) p=false)).
Definition tagged (s:nat->IFF) j k u i :=
 dep (fst (s u)) i k=true /\ (forall t,(u<=t<j)%nat -> cleared (fst (s t)) k=false).
Lemma earlier env s j : trace env s (S j) -> trace env s j.
Proof.
 intros (T&P&D&N). split;[intros t B;apply T;lia|]. split;[intros t B;apply P;lia|].
 split;[intros t B;apply D;lia|intros t i B;apply N;lia].
Qed.
Lemma rewind_one start env s j p :
 DutTrace.legal start env s (S j) -> trace env s (S j) ->
 DutTrace.signal (env (S j)) reset_n_id 1 1 -> 0<=p<64 -> MemReadyStore.live (fst (s (S j))) p=true ->
 let st:=fst (s j) in let after:=fst (s (S j)) in
 (0<j)%nat /\ DutTrace.signal (env j) reset_n_id 1 1 /\
 delta st p=delta after p+pop st /\ SqCursor.committed after=SqCursor.committed st+gain st-pop st /\
 (SqNextControl.fresh st p=false -> MemReadyStore.live st p=true).
Proof.
 intros L T R1 Q X st after. pose proof (DutEdge.previous _ _ _ _ L) as O.
 destruct (Frame.at_edge _ _ _ _ O) as [d H].
 destruct (RobCapacity.reset_value _ _ _ _ O) as [[|] R].
 2:{ destruct (Frame.at_edge _ _ _ _ L) as [e E].
   apply (live e _ p E Q) in X.
   pose proof (proj2 (StqFastTypeQStep.next _ _ _ _ L)) as Z0.
   destruct (DutInput.at_edge _ _ _ _ O) as [d0 [H0 [A B]]].
   assert (I : rd d0 (fst (s j)) 2 = value 1 (Z.b2z false)) by exact (eq_trans (A _ _ _ Retire.reset_row) (proj2 R)).
   assert (G:flag (fst (s j)) PhysicalGuard.running=false).
   { destruct (Retire.reset_path _ _ false H0 I) as [_ Q0]. unfold flag,word. rewrite Q0. reflexivity. }
   rewrite G in Z0. rewrite Z0 in X. unfold delta in X. pose proof (Z.mod_pos_bound (p-SqCursor.head (fst (s (S j)))) 64 ltac:(lia));lia. }
 pose proof (StqFastTypeQREdge.positive _ _ _ _ O R) as J.
 destruct (earlier _ _ _ T) as (U&_&D&N). specialize (U j ltac:(lia) R).
 pose proof (proj1 T (S j) ltac:(lia) R1) as U1.
 pose proof (proj2 (StqFastTypeQRShift.valid _ _ _ _ O R)) as B.
 assert (Y:gain st<=prefix st (Done.count st)) by
   exact (Z.le_trans _ _ _ (StqFastTypeQRFlush.upper _ _ _ _ L R R1 D N)
    (StqFastTypeQRKeep.monotone st _ _ (proj1 B))).
 destruct (rewind _ _ _ _ p L R U U1 Y Q X) as [K [M C]]. fold st after in K,M,C.
 refine (conj J (conj R (conj K (conj C _)))).
 intro F. apply (live d st p H Q).
 destruct (Z_lt_ge_dec (delta st p) (MemReadyRing.count st));[assumption|].
 assert (M1:SqNextControl.fresh st p=true) by
   (apply (proj2 (exact_range d st H (proj1 U) p Q));unfold StqFastTypeQClamp.amount in M;lia). congruence.
Qed.
Theorem history start env s j p k :
 DutTrace.legal start env s j -> trace env s j -> (0<j)%nat ->
 DutTrace.signal (env j) reset_n_id 1 1 -> 0<=p<64 -> MemReadyStore.live (fst (s j)) p=true ->
 0<=k<32 -> exists u i,generation env s j p u i /\
 (Z.testbit (tag (fst (s j)) p) k=true <-> tagged s j k u i).
Proof.
 induction j as [|j IH];intros L T J R Q X K;[lia|].
 destruct (rewind_one _ _ _ _ _ L T R Q X) as (I&R0&_&_&V).
 destruct (SqNextControl.fresh (fst (s j)) p) eqn:F.
 - destruct (fresh _ _ _ _ _ L Q F) as [i [W A]].
   exists j,i. split.
   + split;[lia|]. split;[exact W|]. intros t B. replace t with j by lia. split;[exact R0|]. split;[exact X|lia].
   + rewrite A,andb_true_iff,negb_true_iff by lia. unfold tagged. split.
     * intros [M Y]. split;[exact M|]. intros t B. now replace t with j by lia.
     * intros [M Y]. split;[exact M|apply Y;lia].
 - specialize (V eq_refl).
   destruct (IH (DutEdge.previous _ _ _ _ L) (earlier _ _ _ T) I R0 Q V K) as [u [i [[B [W Y]] E]]].
   exists u,i. split.
   + split;[lia|]. split;[exact W|]. intros t U. destruct (Nat.eq_dec t j) as [->|N];[auto|apply Y;lia].
   + rewrite (StqFastTypeQBCapture.bit_at _ _ _ _ _ _ L Q K),F,V,andb_true_iff,negb_true_iff,E.
     unfold tagged. split.
     * intros [[M N] P]. split;[exact M|]. intros t U. destruct (Nat.eq_dec t j) as [->|Z0];[exact P|apply N;lia].
     * intros [M N]. split;[split;[exact M|intros t U;apply N;lia]|apply N;lia].
Qed.
End StqFastTypeQBTrace.
