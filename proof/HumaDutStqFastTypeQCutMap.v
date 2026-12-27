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

From Huma Require Import HumaDutStqFastTypeQFree HumaDutMemReadyStore HumaDutMemReadyRing.


From Huma Require Import HumaDutStqArray.

From Huma Require Import HumaDutStqFastTypeQIdentity.

From Huma Require Import HumaDutRobDoneDispatch.
From Huma Require Import HumaDutRobDoneSend.

From Huma Require HumaStoreChecker.
From Huma Require Import HumaDutStqFastTypeQIdOr.
From Huma Require Import HumaDutSqNextWbPins HumaDutStqArray HumaDutStqRead HumaDutSqWbd HumaDutReadTree.



From Huma Require Import HumaDutRobDoneRecovery HumaDutRobDoneCapacity.
From Huma Require Import HumaDutNpcNextPacket HumaDutNpcDeepLaunch HumaDutNpcDeepRelay
 HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextDispatch.

From Huma Require Import HumaDutRobDoneStep HumaDutRobDoneOrigin HumaDutRobDoneSpan
 HumaDutRobDoneOccupancy HumaDutSqPrefix.
From Huma Require Import HumaDutStqFastTypeQRing HumaDutWbRobIngress.
From Huma Require Import HumaDutStqFastTypeQREdge.
From Huma Require Import HumaDutStqFastTypeQCredit HumaStore HumaDutSqGates.
From Huma Require Import HumaDutRobDoneSurvival.
From Huma Require Import HumaDutStqFastTypeQRInventory HumaDutStqFastTypeQStep HumaDutStqFastTypeQFree.
From Huma Require Import HumaDutStqFastTypeQRKeep.
From Huma Require Import HumaDutStqFastTypeQClamp.
From Huma Require Import HumaDutStqFastTypeQRReset.
From Huma Require Import HumaDutStqFastTypeQRShift HumaDutRobDoneGrant.
From Huma Require Import HumaDutStqFastTypeQRFlush HumaDutIrqWindow.

From Huma Require Import HumaDutStqFastTypeQIdentity HumaDutStqFastTypeQIdOr.

From Huma Require Import HumaDutStqFastTypeQRWindow.
From Huma Require Import HumaDutStqFastTypeQRMap.

From Huma Require Import HumaDutRobDoneRoom.

Module StqFastTypeQCutMap.
Import StqFastTypeQCredit StqFastTypeQStep StqFastTypeQRInventory StqFastTypeQRing RobOccupancy
 StqFastTypeQClamp StqFastTypeQFree StqFastTypeQIdentity StqFastTypeQRWindow StqFastTypeQRMap.
Definition ordered st :=
 forall p,0<=p<64 -> SqCursor.committed st<=delta st p<MemReadyRing.count st ->
 exists x,link st p x.
Lemma reset start env s t :
 DutTrace.legal start env s (S t) -> DutTrace.signal (env t) reset_n_id 1 0 ->
 ordered (fst (s (S t))).
Proof.
 intros L R p Q X.
 pose proof (RobOccupancy.on_trace _ _ _ _ false L R) as Z0.
 destruct (StqFastTypeQRReset.reset _ _ _ _ L R) as [_ U].
 rewrite Z0,zero in U. lia.
Qed.
Lemma old d st after p x : observed d st -> edge st after -> gain st=prefix st (used st) ->
 0<=p<64 -> link st p x -> SqCursor.committed st+gain st<=delta st p -> stored after p=stored st p ->
 rank_at st after p (x-used st).
Proof.
 intros H [E _] J Q [X [S [Y D]]] W K.
 pose proof (proj1 (proj2 (proj2 E))) as B. unfold RobCapacity.bounded in B.
 pose proof (proj1 (RobTally.range (fun i=>store st (Z.of_nat i)) (Z.to_nat x))) as P. fold (prefix st x) in P.
 
 assert (U:used st<=x).
 { destruct (Z_le_gt_dec (used st) x);[assumption|].
   pose proof (StqFastTypeQRKeep.monotone st (x+1) (used st) ltac:(lia)) as M.
   rewrite grow,S in M by lia. change (Z.b2z true) with 1 in M. lia. }
 unfold rank_at. rewrite (moved st after (x-used st) E ltac:(lia) ltac:(lia)).
 unfold store,idx. rewrite (RobOrigin.move st after _ (proj1 E)).
 replace (used st+(x-used st)) with x by lia. fold (idx st x). rewrite (proj2 (proj2 (proj2 E)) x X).
 split;[lia|]. split;[exact S|]. rewrite K,Y. split;[reflexivity|lia].
Qed.
Theorem move start env s t :
 DutTrace.legal start env s (S t) -> DutTrace.signal (env t) reset_n_id 1 1 ->
 DutTrace.signal (env (S t)) reset_n_id 1 1 ->
 RobHistory.redirects env s t -> StqFastTypeQPlain.no_atomic s (S t) ->
 let st:=fst (s t) in let after:=fst (s (S t)) in
 total st -> total after -> ordered st ->
 (flag st 89879=false -> gain st=prefix st (used st)) -> ordered after.
Proof.
 intros L R R1 D N st after T U W J p Q [Z0 X].
 pose proof (DutEdge.previous _ _ _ _ L) as O.
 pose proof (StqFastTypeQREdge.positive _ _ _ _ O R) as I.
 destruct (Frame.at_edge _ _ _ _ O) as [d H]. destruct (Frame.at_edge _ _ _ _ L) as [e E].
 destruct (StqFastTypeQRShift.valid _ _ _ _ O R) as [V B].
 assert (N0:StqFastTypeQPlain.no_atomic s t) by (intros x y M;apply N;lia).
 assert (Y:gain st<=prefix st (Done.count st)) by
   exact (Z.le_trans _ _ _ (StqFastTypeQRFlush.upper _ _ _ _ L R R1 D N0)
    (StqFastTypeQRKeep.monotone st _ _ (proj1 B))).
 destruct (rewind _ _ _ _ p L R T U Y Q (proj2 (live e after p E Q) X)) as [K [M C]]. fold st after in K,M,C.
 
 assert (A:Done.count after=RobCapacity.next_count st).
 { pose proof (on_trace _ _ _ _ true L R) as G. change (Done.count after=update st) in G.
   now rewrite G,(proj1 (RobCapacity.step d st H V)). }
 assert (B0:0<=Done.count after) by exact (proj1 (proj1 (RobCapacity.on_trace _ _ _ _ L))).
 pose proof (capture _ _ _ _ _ L Q) as P. change (stored after p=if SqNextControl.fresh st p then incoming st p else stored st p) in P.
 destruct (SqNextControl.fresh st p) eqn:F.
 - destruct (StqFastTypeQIdOr.dispatched d st p H Q F) as [i [G Z1]].
   rewrite Z1 in P. pose proof (proj1 (exact_range d st H (proj1 T) p Q) F) as L1.
   assert (Z2:flag st 89879=false).
   { destruct (flag st 89879) eqn:D1;[|reflexivity].
     unfold RobCapacity.next_count in A. rewrite D1 in A. destruct U as [_ U]. rewrite A,zero in U.
     destruct T. lia. }
   exists (Done.count st-used st+RobEnqueue.rank st i).
   apply (attach st after p _ U B0 X K C).
   exact (new d s t after p i H N I T (StqFastTypeQREdge.step _ _ _ _ L R Z2) (J Z2) G P).
 - assert (L1:delta st p<MemReadyRing.count st).
   { destruct (Z_lt_ge_dec (delta st p) (MemReadyRing.count st));[assumption|].
     assert (M1:SqNextControl.fresh st p=true) by
       (apply (proj2 (exact_range d st H (proj1 T) p Q));unfold amount in M;lia). congruence. }
   destruct (W p Q ltac:(pose proof (RobTally.range (accept_i st) 8%nat);unfold gain in *;lia)) as [x Y0].
   assert (Z2:flag st 89879=false).
   { destruct (flag st 89879) eqn:D1;[|reflexivity].
     unfold RobCapacity.next_count in A. rewrite D1 in A. destruct U as [_ U]. rewrite A,zero in U. lia. }
   exists (x-used st). apply (attach st after p _ U B0 X K C).
   exact (old d st after p x H (StqFastTypeQREdge.step _ _ _ _ L R Z2) (J Z2) Q Y0 ltac:(lia) P).
Qed.
End StqFastTypeQCutMap.
