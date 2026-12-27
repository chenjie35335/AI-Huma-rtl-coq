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
Module StqFastTypeQRFlush.
Import StqFastTypeQCredit StqFastTypeQStep StqFastTypeQRInventory StqFastTypeQRing RobOccupancy
 StqFastTypeQClamp.
Lemma upper start env s j :
 DutTrace.legal start env s (S j) -> DutTrace.signal (env j) reset_n_id 1 1 ->
 DutTrace.signal (env (S j)) reset_n_id 1 1 ->
 RobHistory.redirects env s j -> StqFastTypeQPlain.no_atomic s j ->
 let st:=fst (s j) in gain st<=prefix st (used st).
Proof.
 intros L R R1 D N st. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H]. destruct (RobSpan.spec d st H) as [B W].
 assert (A:forall i,(i<=8)%nat ->
   RobTally.tally (accept_i st) i<=prefix st (Z.of_nat (Nat.min i (RobSpan.count st)))).
 { intros i I. induction i as [|i IH];[reflexivity|].
   cbn [RobTally.tally]. specialize (IH ltac:(lia)). unfold accept_i at 2.
   rewrite (SqPrefix.matching d st H i ltac:(lia)). unfold HumaStore.cm_match.
   change (RobTally.tally (accept_i st) i + Z.b2z
    (StqCommit.rob_store st i && (negb (StqCommit.rob_store st i) || (SqGates.complete st i && SqGates.aligned st i)) && SqGates.before st i)
    <=prefix st (Z.of_nat (Nat.min (S i) (RobSpan.count st)))).
   destruct (lt_dec i (RobSpan.count st)) as [U|U].
   - assert (E:Priority.event (env j) (env (S j)) (fst (s j)) i)
       by exact (conj R1 (conj R (proj2 (W i) U))).
     rewrite Nat.min_l in IH by lia. rewrite Nat.min_l by lia.
     replace (Z.of_nat (S i)) with (Z.of_nat i+1) by lia. rewrite grow by lia.
     pose proof (StqFastTypeQRCursor.pin _ _ _ _ _ i L E D N ltac:(lia)) as Y.
     cbv zeta in Y. fold st in Y. rewrite <-Y.
     destruct (StqCommit.rob_store st i), (SqGates.complete st i && SqGates.aligned st i), (SqGates.before st i);
       cbn [andb orb negb Z.b2z];lia.
   - rewrite Nat.min_r in IH by lia. rewrite Nat.min_r by lia.
     assert (F:StqCommit.rob_store st i=false).
     { unfold StqCommit.rob_store,HumaStore.is_store. cbn [HumaStore.retire].
       assert (M:EdgeRetire.rob_valid st i<>1) by (rewrite W;lia). apply Z.eqb_neq in M. now rewrite M. }
     rewrite F. cbn [andb Z.b2z];lia. }
 specialize (A 8%nat ltac:(lia)). rewrite Nat.min_r in A by lia. exact A.
Qed.
Lemma flushed d st : observed d st -> total st -> flag st 89879=true ->
 gain st<=prefix st (Done.count st) ->
 good d st 7 (node 117306) (credit st).
Proof.
 intros H T F Y.
 pose proof (cap d st H (StqFastTypeQRReset.room _ T)) as A.
 pose proof (allocated d st H (proj1 T)) as B.
 assert (C:PhysicalGuard.read d st 117304 (credit st >? amount st)).
 { apply (compute _ _ H 117304 1 484 528 (VExprBinOp VBinGt (node 114736) (node 115973)) _ ltac:(vm_compute;reflexivity)).
   destruct A as [V A]. destruct B as [W B].
   unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in A,B. rewrite A,B.
   change (value 1 (Z.land ((Z.b2z (Z.gtb (credit st mod 2^7) (amount st mod 2^7)) mod 2) mod 2) 1) =
      value 1 (Z.b2z (credit st >? amount st))).
   rewrite (Z.mod_small _ _ V),(Z.mod_small _ _ W). destruct (_ >? _);reflexivity. }
 assert (D:(credit st >? amount st)=false).
 { pose proof (RobTally.range (StqFastTypeQCursor.enabled st) 8%nat). destruct T.
   destruct (_ >? _) eqn:X;[apply Z.gtb_lt in X|reflexivity]. unfold credit,amount,StqFastTypeQCursor.total,StqFastTypeQCursor.count in *;lia. }
 rewrite D in C.
 pose proof (LoadLogic.mux _ _ H 117305 486 684 7 117304 (node 115973) (node 114736) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) C B A) as G.
 pose proof (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto)) as X. rewrite F in X.
 exact (LoadLogic.mux _ _ H 117306 492 47 7 89879 (node 117305) (node 115973) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) X G B).
Qed.
Lemma normal d st : observed d st -> total st -> flag st 89879=true ->
 flag st 236994=false -> gain st<=prefix st (Done.count st) -> kept st=credit st.
Proof.
 intros H T F V Y.
 pose proof (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto)) as W. rewrite V in W.
 assert (M:drives (Pin 117545 786 49) 7 (VExprCond (node 236994) (node 279557) (node 117306))) by
   (vm_compute;reflexivity).
 exact (Stq.result _ _ H _ _ _ _ M (proj2 (LoadLogic.mux _ _ H _ _ _ 7 _ _ _ _ _ _ M ltac:(lia)
   W (PhysicalPc.get d st H 279557 7 786 24 ltac:(vm_compute;auto)) (flushed d st H T F Y)))).
Qed.
Theorem move start env s t :
 DutTrace.legal start env s (S t) -> DutTrace.signal (env t) reset_n_id 1 1 ->
 DutTrace.signal (env (S t)) reset_n_id 1 1 ->
 RobHistory.redirects env s t -> StqFastTypeQPlain.no_atomic s t ->
 let st:=fst (s t) in let after:=fst (s (S t)) in
 total st -> flag st 89879=true -> flag st 236994=false -> total after.
Proof.
 intros L R R1 D N st after T F Z0.
 pose proof (DutEdge.previous _ _ _ _ L) as O.
 destruct (Frame.at_edge _ _ _ _ O) as [d H].
 destruct (StqFastTypeQRShift.valid _ _ _ _ O R) as [V B]. fold st in V,B.
 pose proof (upper _ _ _ _ L R R1 D N) as Y. fold st in Y.
 pose proof (normal d st H T F Z0 (Z.le_trans _ _ _ Y (StqFastTypeQRKeep.monotone st _ _ (proj1 B)))) as X.
 apply (StqFastTypeQRReset.update _ _ _ _ L R T).
 - fold st. rewrite X. unfold credit. lia.
 - fold st after. rewrite X. pose proof (on_trace _ _ _ _ true L R) as A. change (Done.count after=update st) in A.
   rewrite A,(proj1 (RobCapacity.step d st H V)). unfold RobCapacity.next_count. rewrite F,zero. lia.
Qed.
End StqFastTypeQRFlush.
