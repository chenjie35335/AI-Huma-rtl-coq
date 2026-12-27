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
From Huma Require Import HumaDutStqFastTypeQOrigin HumaDutNpcNextGates HumaDutNpcNextExpect
 HumaDutNpcNextCarry HumaDutNpcNextTable HumaDutNpcNextPort HumaDutWbRobCommit HumaDutSqNextWb
 HumaDutSqNextFields HumaDutSqNextEntries HumaDutRobDoneProgress.
From Huma Require Import HumaDutStqFastTypeQGrant HumaDutStqFastTypeQPlain HumaDutStqFastTypeQRank
 HumaDutStqCommit HumaDutNpc HumaDutLdEnable HumaDutSqNextGeneration.

From Huma Require Import HumaDutLdOwnerClass HumaDutRobDoneOffers.
From Huma Require Import HumaDutStqFastTypeQOpClass.
From Huma Require Import HumaDutStqFastTypeQFree HumaDutMemReadyStore HumaDutMemReadyRing.


From Huma Require Import HumaDutStqArray HumaDutStqFastTypeQExact.

From Huma Require Import HumaDutStqFastTypeQIdentity.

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

From Huma Require Import HumaDutStqFastTypeQRAge HumaDutStqFastTypeQCredit HumaStore HumaDutSqGates.
From Huma Require Import HumaDutRobDoneSurvival.
From Huma Require Import HumaDutStqFastTypeQRInventory HumaDutStqFastTypeQStep HumaDutStqFastTypeQFree.
From Huma Require Import HumaDutStqFastTypeQRKeep.
From Huma Require Import HumaDutStqFastTypeQClamp.

From Huma Require Import HumaDutRobDoneGrant.
From Huma Require Import HumaDutIrqWindow.

From Huma Require Import HumaDutStqFastTypeQIdentity.
From Huma Require Import HumaDutStqFastTypeQRHit.
From Huma Require Import HumaDutStqFastTypeQRWindow.
Module StqFastTypeQRMap.
Import StqFastTypeQCredit StqFastTypeQStep StqFastTypeQRInventory StqFastTypeQRing RobOccupancy
 StqFastTypeQClamp StqFastTypeQFree StqFastTypeQIdentity StqFastTypeQRWindow.
Definition rank_at st after p x :=
 0<=x /\ store after x=true /\ stored after p=RobProgress.address after x /\
 delta st p=SqCursor.committed st+gain st+prefix after x.
Lemma attach st after p x : total after -> 0<=Done.count after ->
 delta after p<MemReadyRing.count after ->
 delta st p=delta after p+pop st ->
 SqCursor.committed after=SqCursor.committed st+gain st-pop st ->
 rank_at st after p x -> link after p x.
Proof.
 intros [_ T] U V D C [X [A [B R]]].
 assert (I:x<Done.count after).
 { destruct (Z_lt_ge_dec x (Done.count after));[assumption|].
   pose proof (StqFastTypeQRKeep.monotone after (Done.count after) x ltac:(lia)). lia. }
 refine (conj (conj X I) (conj A (conj B _))). lia.
Qed.
Lemma old d st after p x : observed d st -> edge st after -> gain st=prefix st (used st) ->
 0<=p<64 -> link st p x -> SqWbd.wbd st p=false -> stored after p=stored st p ->
 rank_at st after p (x-used st).
Proof.
 intros H [E _] J Q [X [S [Y D]]] W K.
 pose proof (proj1 (proj2 (proj2 E))) as B. unfold RobCapacity.bounded in B.
 pose proof (proj1 (RobTally.range (fun i=>store st (Z.of_nat i)) (Z.to_nat x))) as P. fold (prefix st x) in P.
 pose proof (StqFastTypeQRHit.not_paid d st p H Q W ltac:(lia)) as C.
 assert (U:used st<=x).
 { destruct (Z_le_gt_dec (used st) x);[assumption|].
   pose proof (StqFastTypeQRKeep.monotone st (x+1) (used st) ltac:(lia)) as M.
   rewrite grow,S in M by lia. change (Z.b2z true) with 1 in M. lia. }
 unfold rank_at. rewrite (moved st after (x-used st) E ltac:(lia) ltac:(lia)).
 unfold store,idx. rewrite (RobOrigin.move st after _ (proj1 E)).
 replace (used st+(x-used st)) with x by lia. fold (idx st x). rewrite (proj2 (proj2 (proj2 E)) x X).
 split;[lia|]. split;[exact S|]. rewrite K,Y. split;[reflexivity|lia].
Qed.
Theorem new d s t after p i : observed d (fst (s t)) -> StqFastTypeQPlain.no_atomic s (S t) ->
 (0<t)%nat -> let st:=fst (s t) in total st -> edge st after -> gain st=prefix st (used st) ->
 StqFastTypeQExact.writer st p i -> stored after p=RobDispatch.index st i ->
 rank_at st after p (Done.count st-used st+RobEnqueue.rank st i).
Proof.
 intros H N T st U E J [A [W Z0]] K. pose proof (proj1 A) as I.
 pose proof (StqFastTypeQGrant.enough d st H _ A W) as X.
 assert (D:delta st p=MemReadyRing.count st+StqFastTypeQRank.rank st i).
 { rewrite <- Z0. exact (offset d st H (proj1 U) _ X). }
 assert (Y:StqFastTypeQOrigin.kind st i=6).
 { pose proof (StqFastTypeQOpClass.request d st i H A) as V.
   assert (L:StqFastTypeQOrigin.kind st i<>18) by exact (N t i ltac:(lia) A W).
   apply Z.eqb_neq in L. rewrite W,L,andb_false_l,orb_false_r in V. symmetry in V. now apply Z.eqb_eq in V. }
 pose proof (proj1 (proj2 (proj2 (proj1 E)))) as B. unfold RobCapacity.bounded in B.
 destruct (RobEnqueue.position d st H _ A) as [M G]. unfold RobEnqueue.target in G.
 pose proof (appended st after i E ltac:(lia)) as R.
 assert (P:RobTally.tally (fun k=>RobTally.take st k && (StqFastTypeQOrigin.kind st k=?6)) i=
   StqFastTypeQRank.rank st i).
 { rewrite <- (StqFastTypeQExact.prefix d st H i A).
   exact (StqFastTypeQRAge.tally d s t (S t) i H N ltac:(lia) ltac:(lia)). }
 rewrite P in R. unfold rank_at,store,idx. rewrite (RobOrigin.move _ _ _ (proj1 (proj1 E))).
 replace (used st+(Done.count st-used st+RobEnqueue.rank st i)) with (Done.count st+RobEnqueue.rank st i) by lia.
 fold (idx st (Done.count st+RobEnqueue.rank st i)). rewrite (proj2 E i A),Y,K,G.
 destruct U. split;[lia|]. split;[reflexivity|]. split;[reflexivity|lia].
Qed.
End StqFastTypeQRMap.
