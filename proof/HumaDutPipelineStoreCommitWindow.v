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


From Huma Require Import HumaDutStqFastTypeQRHit HumaDutStqFastTypeQReverse HumaDutStqFastTypeQHit
 HumaDutStqFastTypeQBOrder HumaDutPipelineStoreCommitPins HumaDutStqRead HumaDutStqFastTypeQPins.
Module PipelineStoreCommitWindow.
Import StqFastTypeQCredit StqFastTypeQFree SqGates PipelineStoreCommitPins.
Section Net.
Variables d st:State.
Hypothesis H:observed d st.
Lemma compare i q : (i<8)%nat -> 0<=q<64 ->
 drives (PipelineStoreCommitPins.eq q i) 1 (test q i) ->
 PhysicalGuard.read d st (id (PipelineStoreCommitPins.eq q i)) (StqTrace.qid st i=?q).
Proof.
 intros I Q D. destruct (good_tap _ _ H 6 (StqRead.idx (StqTrace.bus i)) ltac:(lia)
   (proj1 (StqTrace.cert i I))) as [B A].
 change (0<=StqTrace.qid st i<2^6) in B.
 apply (compute _ _ H _ _ _ _ _ _ D). unfold test. destruct (q=?0) eqn:J.
 - apply Z.eqb_eq in J. subst q. unfold ev,RV.resize,RV.cast,ref,node. cbn [evalExpr sfbits]. unfold ev in A. rewrite A. change (pick st 6 (StqRead.idx (StqTrace.bus i))) with (StqTrace.qid st i).
   set (x:=StqTrace.qid st i) in *.
   change (value 1 (Z.land ((Z.b2z ((x mod 2^6) =? 0) mod 2) mod 2) 1) = value 1 (Z.b2z (x =? 0))).
   rewrite (Z.mod_small _ _ B). destruct (x=?0);reflexivity.
 - unfold ev,RV.resize,RV.cast,ref,node. cbn [evalExpr sfbits]. unfold ev in A. rewrite A. change (pick st 6 (StqRead.idx (StqTrace.bus i))) with (StqTrace.qid st i).
   set (x:=StqTrace.qid st i) in *.
   change (value 1 (Z.land ((Z.b2z ((x mod 2^6) =? (q mod 2^6)) mod 2) mod 2) 1) = value 1 (Z.b2z (x =? q))).
   rewrite (Z.mod_small _ _ B), (Z.mod_small q (2^6) ltac:(lia)). destruct (x=?q);reflexivity.
Qed.
Lemma target q : 0<=q<64 -> SqNextControl.commit st q=true ->
 exists i,(i<8)%nat /\ accept_i st i=true /\ StqTrace.qid st i=q.
Proof.
 intros Q W. destruct (valid_at _ Q) as [D C].
 destruct (StqFastTypeQReverse.some d st H (hit q) _ (fun i I=>StqFastTypeQHit.width _ _ (proj1 (C i I))) D W) as [i [I V]].
 destruct (C i I) as [A B].
 unfold flag_of in V. rewrite (ReadRoute.bit_value _ _ _ _ (Stq.conjunction d st H _ _ _ _ _ A
   (flagbit d st H _ (proj2 (checks i I))) (compare i q I Q B))),andb_true_iff,Z.eqb_eq in V.
 exists i. exact (conj I V).
Qed.
Lemma excluded q:0<=q<64 -> SqCursor.committed st+gain st<=delta st q -> SqNextControl.commit st q=false.
Proof.
 intros Q G. destruct (SqNextControl.commit st q) eqn:F;[|reflexivity].
 destruct (target q Q F) as (i&I&W&Y).
 pose proof (proj2 (StqFastTypeQRHit.acknowledged _ _ _ H I W)) as C.
 pose proof (StqFastTypeQBOrder.earlier_tally (accept_i st) (S i) 8%nat I) as U.
 cbn [RobTally.tally] in U. rewrite W,C in U.
 assert (M:SqCursor.count st i<gain st).
 { change (SqCursor.count st i+1<=gain st) in U. lia. }
 rewrite (StqFastTypeQRHit.accept _ _ _ H I),SqPrefix.group in W.
 apply andb_true_iff in W as [S W]. rewrite S in W.
 apply andb_true_iff in W as [_ W]. cbn [negb orb] in W.
 unfold aligned in W. apply andb_true_iff in W as [_ X]. apply Z.eqb_eq in X.
 rewrite Y,MemReadyPermit.identity in X. unfold HumaStore.ptr in X.
 unfold delta in G. rewrite X,Zminus_mod_idemp_l in G by lia.
 replace (SqCursor.head st+(SqCursor.committed st+SqCursor.count st i)-SqCursor.head st)
   with (SqCursor.committed st+SqCursor.count st i) in G by lia.
 assert (Z:0<=SqCursor.committed st).
 { unfold SqCursor.committed,word. destruct (PhysicalPc.get d st H 247221 7 856 711 ltac:(vm_compute;auto)) as [D A].
   rewrite (proj1 (typed d st H 856 711 247221 7 ltac:(vm_compute;auto))) in A. rewrite A. exact (proj1 D). }
 pose proof (SqCursor.bound st i). pose proof (Z.mod_pos_bound (SqCursor.committed st+SqCursor.count st i) 64 ltac:(lia)).
 rewrite Z.mod_small in G by lia. lia.
Qed.
End Net.
End PipelineStoreCommitWindow.
