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
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutStqCommit HumaDutNpc HumaDutLdEnable
 HumaDutSqNextGeneration.

From Huma Require Import HumaDutLdOwnerClass HumaDutRobDoneOffers.
From Huma Require Import HumaDutStqFastTypeQOpClass.
From Huma Require Import HumaDutMemReadyStore HumaDutMemReadyRing.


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
From Huma Require Import HumaDutStqFastTypeQRing HumaDutWbRobIngress.

From Huma Require Import HumaDutStqFastTypeQCredit HumaStore HumaDutSqGates.
Module StqFastTypeQRCursor.
Import StqFastTypeQRing StqFastTypeQCredit.
Lemma pin start env s j i h :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 RobHistory.redirects env s j -> StqFastTypeQPlain.no_atomic s j ->
 (h<=i)%nat -> let st:=fst (s j) in
 StqCommit.rob_store st h = store st (Z.of_nat h).
Proof.
 intros L E R N D st.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (RobPhysical.event _ _ _ _ _ L E) as [I [_ [_ A]]].
 destruct (A h D) as [B [Y _]]. fold st in B,Y.
 set (n:=RobPhysical.index st h) in *.
 assert (J:(n mod 8<8)%nat) by (apply Nat.mod_upper_bound;lia).
 assert (K:(n/8<16)%nat) by (apply Nat.div_lt_upper_bound;lia).
 assert (T:Npc.ty st h = NpcNextDispatch.ty st n) by exact (proj1 (SqNextFields.fields d st H h _ _ J K Y)).
 assert (W:0<=Npc.ty st h<32).
 { unfold Npc.ty. enough (P:proper 5 (Npc.rob h 0)) by exact (proj1 (good_tap d st H 5 _ ltac:(lia) P)).
   do 8 (destruct h;[vm_compute;repeat constructor;discriminate|]);lia. }
 assert (V:EdgeRetire.rob_valid st h=1).
 { pose proof (proj2 (RobSpan.spec d st H)) as X. apply X.
   pose proof (proj1 (X i) (proj2 (proj2 E)));lia. }
 assert (F:idx st (Z.of_nat h)=n) by (unfold idx;rewrite <-RobProgress.index;unfold n;lia).
 unfold store,row. rewrite F,<-T,Z.mod_small by lia.
 apply Bool.eq_true_iff_eq. rewrite Z.eqb_eq. split.
 - exact (StqFastTypeQOpClass.simple _ _ _ _ _ _ L E R N D).
 - intro X. unfold StqCommit.rob_store,HumaStore.is_store. cbn [HumaStore.retire HumaStore.kind HumaStore.amo].
   rewrite V,X. reflexivity.
Qed.
Theorem count start env s j i h :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 RobHistory.redirects env s j -> StqFastTypeQPlain.no_atomic s j ->
 (h<=S i)%nat -> let st:=fst (s j) in
 SqCursor.count st h = prefix st (Z.of_nat h).
Proof.
 intros L E R N D. cbv zeta. induction h as [|h IH];[reflexivity|].
 rewrite SqCursor.rank,IH by lia.
 replace (Z.of_nat (S h)) with (Z.of_nat h+1) by lia.
 rewrite grow by lia. now rewrite (pin _ _ _ _ _ h L E R N ltac:(lia)).
Qed.
Lemma matching start env s j i :
 DutTrace.legal start env s j -> (i<8)%nat ->
 (StqCommit.rob_store (fst (s j)) i=true -> SqNextPermit.owned s j i) ->
 let st:=fst (s j) in accept_i st i=StqCommit.rob_store st i.
Proof.
 intros L I O st. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 unfold accept_i. rewrite (SqPrefix.matching d st H _ I). unfold HumaStore.cm_match.
 change (StqCommit.rob_store st i && (negb (StqCommit.rob_store st i) || (SqGates.complete st i && SqGates.aligned st i)) && SqGates.before st i=StqCommit.rob_store st i).
 destruct (StqCommit.rob_store st i) eqn:K;[|reflexivity].
 assert (B:SqGates.before st (S i)=true).
 { apply SqNextPermit.all_stores. intros k J X.
   destruct (O K k ltac:(lia) X) as [M W]. split;[exact M|].
   pose proof (proj1 (StqTrace.on_trace _ _ _ _ k L ltac:(lia))) as Q.
   pose proof (proj2 (SqNextPermit.reconstruction _ _ _ _ _ L Q)) as Y.
   unfold st. destruct j;[exact W|]. rewrite (proj1 (Y ltac:(discriminate))). exact W. }
 rewrite SqPrefix.group,K in B. rewrite andb_comm. exact B.
Qed.
Theorem retired start env s j :
 DutTrace.legal start env s (S j) -> DutTrace.signal (env j) reset_n_id 1 1 ->
 DutTrace.signal (env (S j)) reset_n_id 1 1 ->
 RobHistory.redirects env s j -> StqFastTypeQPlain.no_atomic s j ->
 (forall i,Priority.event (env j) (env (S j)) (fst (s j)) i -> SqNextPermit.owned s j i) ->
 let st:=fst (s j) in gain st=prefix st (RobOccupancy.used st).
Proof.
 intros L R R1 D N X st. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H]. destruct (RobSpan.spec d st H) as [B W].
 assert (A:forall i,(i<=8)%nat ->
   RobTally.tally (accept_i st) i=prefix st (Z.of_nat (Nat.min i (RobSpan.count st)))).
 { intros i I. induction i as [|i IH];[reflexivity|].
   cbn [RobTally.tally]. rewrite IH by lia.
   destruct (lt_dec i (RobSpan.count st)) as [U|U].
   - assert (E:Priority.event (env j) (env (S j)) (fst (s j)) i)
       by exact (conj R1 (conj R (proj2 (W i) U))).
     rewrite Nat.min_l,Nat.min_l by lia.
     replace (Z.of_nat (S i)) with (Z.of_nat i+1) by lia. rewrite grow by lia.
     unfold st. rewrite (matching _ _ _ _ i P ltac:(lia) (fun _=>X i E)).
     now rewrite (pin _ _ _ _ _ i L E D N ltac:(lia)).
   - rewrite Nat.min_r,Nat.min_r by lia.
     assert (F:StqCommit.rob_store st i=false).
     { unfold StqCommit.rob_store,HumaStore.is_store. cbn [HumaStore.retire].
       assert (M:EdgeRetire.rob_valid st i<>1) by (rewrite W;lia). apply Z.eqb_neq in M. now rewrite M. }
     assert (V:accept_i st i=StqCommit.rob_store st i).
     { apply (matching _ _ _ _ i P ltac:(lia)). unfold st in F. now rewrite F. }
     rewrite V,F. change (Z.b2z false) with 0. lia. }
 specialize (A 8%nat ltac:(lia)). rewrite Nat.min_r in A by lia. exact A.
Qed.
End StqFastTypeQRCursor.
