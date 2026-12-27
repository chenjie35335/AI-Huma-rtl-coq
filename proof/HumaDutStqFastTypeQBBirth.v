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
From Huma Require Import HumaDutStqFastTypeQGrant HumaDutStqFastTypeQCursor HumaDutStqFastTypeQPlain
 HumaDutStqFastTypeQRank HumaDutStqFastTypeQSend HumaDutStqCommit HumaDutNpc HumaDutLdEnable
 HumaDutSqNextGeneration.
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
From Huma Require Import HumaDutStqFastTypeQRing HumaDutWbRobIngress.
From Huma Require Import HumaDutStqFastTypeQREdge.
From Huma Require Import HumaDutStqFastTypeQRAge HumaDutStqFastTypeQCredit HumaStore HumaDutSqGates.
From Huma Require Import HumaDutRobDoneSurvival.
From Huma Require Import HumaDutStqFastTypeQStep HumaDutStqFastTypeQFree.

From Huma Require Import HumaDutStqFastTypeQClamp HumaDutStqFastTypeQPop HumaDutStqFastTypeQCursor.

From Huma Require Import HumaDutRobDoneGrant.
From Huma Require Import HumaDutIrqWindow.
From Huma Require Import HumaDutStqFastTypeQRRepair.
From Huma Require Import HumaDutStqFastTypeQIdentity.
From Huma Require Import HumaDutStqFastTypeQRHit.



From Huma Require Import HumaDutStqFastTypeQCutPrefix HumaDutRobDoneRoom.
From Huma Require Import HumaDutStqFastTypeQCutClamp HumaDutStqFastTypeQCutRotate.
From Huma Require Import HumaDutStqFastTypeQCutWires HumaDutStqFastTypeQCutPath.




Module StqFastTypeQBBirth.
Import StqFastTypeQRing RobOccupancy RobRecover.
Definition branch env (s:nat->IFF) j n a b :=
 RobHistory.continuous env s a j n /\ RobEnqueue.active (fst (s a)) b /\ RobDispatch.index (fst (s a)) b=Z.of_nat n.
Definition slot st:=Z.to_nat (redirect st).
Definition label st:=word st 236989.
Definition mark st n:=SqCursor.committed st+prefix st (age st n+1).
Definition through st b:=RobTally.tally (StqFastTypeQExact.accepted st) (S b).
Definition birth st b:=MemReadyRing.count st+through st b.
Lemma excludes d st : observed d st -> flag st 236994=true -> flag st 89879=false.
Proof.
 intros H M.
 pose proof (StqFastTypeQRRepair.suspended d st H M) as B. unfold used,RobSpan.count in B.
 pose proof (proj1 (CsrIrq.actual d st H)) as A.
 pose proof (tap_bit _ _ H 58453 279 522 ltac:(vm_compute;auto)) as G.
 pose proof (CsrIrq.lor _ _ H 58454 286 41 58447 58453 _ _ ltac:(vm_compute;reflexivity) A G) as U.
 pose proof (CsrIrq.land _ _ H 89879 287 110 58454 89878 _ _ ltac:(vm_compute;reflexivity)
   U (tap_bit _ _ H 89878 269 585 ltac:(vm_compute;auto))) as R.
 rewrite (ReadRoute.bit_value _ _ _ _ R). rewrite (RobGrant.single_mask _ _ H) in B.
 destruct (CsrIrq.taken st || flag st 58453);[discriminate|reflexivity].
Qed.
Lemma physical d st : observed d st -> in_window st -> resident st (slot st) /\
 age st (slot st)=RobRecover.offset st /\ 0<=label st<32.
Proof.
 intros H I. destruct (PhysicalPc.get d st H 236996 7 849 1024 ltac:(vm_compute;auto)) as [X _].
 fold (redirect st) in X. change (0<=redirect st<128) in X.
 unfold slot,age. rewrite Z2Nat.id by lia.
 split;[|exact (conj eq_refl (proj1 (PhysicalPc.get d st H 236989 5 849 1017 ltac:(vm_compute;auto))))].
 split;[lia|]. exists (RobRecover.offset st). split.
 - exact (conj (proj1 (proj1 (RobRecover.offset_value _ _ H))) I).
 - unfold RobProgress.address,RobRecover.offset. rewrite Z.add_mod_idemp_r by lia.
   replace (RobCursor.head st+(redirect st-RobCursor.head st)) with (redirect st) by lia.
   now rewrite Z.mod_small,Z2Nat.id by lia.
Qed.
Theorem origin start env s j :
 DutTrace.legal start env s (S j) -> DutTrace.signal (env j) reset_n_id 1 1 ->
 RobHistory.redirects env s (S j) -> let st:=fst (s j) in flag st 236994=true ->
 exists a b, branch env s j (slot st) a b.
Proof.
 intros L R D st M. pose proof (DutEdge.previous _ _ _ _ L) as O. destruct (Frame.at_edge _ _ _ _ O) as [d H].
 pose proof (D j ltac:(lia) R (StqFastTypeQRRepair.repair d st H M (excludes _ _ H M))) as V.
 assert (D0:RobHistory.redirects env s j) by (intros t T;apply D;lia).
 destruct (RobHistory.resident_source _ _ _ _ _ O (StqFastTypeQREdge.positive _ _ _ _ O R) D0
    (proj1 (physical d st H V))) as [a [C [_ [b [B X]]]]]. exists a,b. exact (conj C (conj B X)).
Qed.
Lemma first start env s j n a b :
 DutTrace.legal start env s j -> StqFastTypeQPlain.no_atomic s j ->
 branch env s j n a b ->
 let st:=fst (s a) in let after:=fst (s (S a)) in
 prefix after (age after n+1)=prefix st (Done.count st)-prefix st (used st)+through st b.
Proof.
 intros L N [[A [C _]] [B X]] st after. fold st in B,X.
 destruct (C a ltac:(lia)) as [R [G U]].
 pose proof (WbRobRetained.prefix _ _ _ _ (S a) L ltac:(lia)) as P.
 pose proof (DutEdge.previous _ _ _ _ P) as P0.
 pose proof (StqFastTypeQREdge.positive _ _ _ _ P0 R) as T.
 destruct (Frame.at_edge _ _ _ _ P0) as [d H].
 destruct (StqFastTypeQRAge.advance _ _ _ _ _ P R G U) as [E [M _]]. fold st after in E,M.
 destruct (RobEnqueue.position d st H b B) as [J Z0]. unfold RobEnqueue.target in Z0.
 assert (Q:idx st (Done.count st + RobEnqueue.rank st b)=n) by (unfold idx;rewrite <-Z0,X;lia).
 destruct (proj1 E) as [_ [V [D _]]]. unfold RobCapacity.bounded in D. unfold RobCapacity.valid in V.
 pose proof (relative st (Done.count st + RobEnqueue.rank st b) ltac:(lia)) as X1. rewrite Q in X1.
 assert (Y:RobEnqueue.rank st (S b)=RobEnqueue.rank st b+1).
 { unfold RobEnqueue.rank. cbn [RobTally.tally]. rewrite (proj2 B). reflexivity. }
 replace (age after n+1) with (Done.count st-used st+RobEnqueue.rank st (S b)) by lia.
 pose proof (proj1 B) as I1. rewrite (appended _ _ (S b) E ltac:(lia)).
 f_equal. exact (StqFastTypeQRAge.tally d s a j (S b) H N ltac:(lia) ltac:(lia)).
Qed.
End StqFastTypeQBBirth.
