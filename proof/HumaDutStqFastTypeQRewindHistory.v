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
From Huma Require Import HumaDutStqFastTypeQSeen HumaDutStqFastTypeQIssue HumaDutStqFastTypeQGrant
 HumaDutStqFastTypeQCursor HumaDutStqFastTypeQRank HumaDutStqFastTypeQSend HumaDutStqCommit
 HumaDutNpc HumaDutLdEnable HumaDutSqNextGeneration.
From Huma Require Import HumaDutStqFastTypeQOpEdge HumaDutStqFastTypeQOpLink.
From Huma Require Import HumaDutLdOwnerClass HumaDutRobDoneOffers.

From Huma Require Import HumaDutStqFastTypeQFree HumaDutMemReadyStore HumaDutMemReadyRing.
From Huma Require Import HumaDutStqFastTypeQWalk.

From Huma Require Import HumaDutStqArray.
From Huma Require Import HumaDutStqFastTypeQIdLayout.
From Huma Require Import HumaDutStqFastTypeQIdentity HumaDutStqFastTypeQPins.
From Huma Require Import HumaDutStqFastTypeQIdCert HumaDutStqFastTypeQHit HumaDutStqFastTypeQReverse.
From Huma Require Import HumaDutStqFastTypeQOwners HumaDutRobDoneDispatch.
From Huma Require Import HumaDutStqFastTypeQRoom HumaDutRobDoneSend.
From Huma Require Import HumaDutStqFastTypeQIdMatrix.
From Huma Require HumaStoreChecker.

From Huma Require Import HumaDutStqFastTypeQStep HumaDutStqFastTypeQWalk HumaDutStqFastTypeQClamp.
From Huma Require Import HumaDutStqFastTypeQRewind.
Module StqFastTypeQRewindHistory.
Import StqFastTypeQStep StqFastTypeQFree StqFastTypeQClamp StqFastTypeQWalk StqFastTypeQSeen.
Theorem older start env s j n a b k p :
 DutTrace.legal start env s j -> RobHistory.continuous env s a j n ->
 RobEnqueue.active (fst (s a)) b -> StqFastTypeQRank.req (fst (s a)) b=true ->
 let q:=StqFastTypeQIssue.index (fst (s a)) b in track s a j q ->
 (a<=k<=j)%nat -> 0<=p<64 -> survives s a k p ->
 MemReadyStore.live (fst (s k)) p=true -> MemReadyStore.live (fst (s a)) p=true.
Proof.
 intros L C A W q U [T K] Q. destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ a L ltac:(lia))) as [d H].
 rewrite (MemReadyRing.membership _ _ H p Q),Z.ltb_lt. fold (delta (fst (s a)) p).
 assert (G:forall t,(a<=t<j)%nat -> MemReadyRing.count (fst (s t))<=64 /\ delta (fst (s t)) q<amount (fst (s t))).
 { intros t B. destruct (Nat.eq_dec t a) as [->|N].
   - pose proof (proj1 U) as M. pose proof (StqFastTypeQGrant.enough _ _ H b A W) as X.
     unfold q,StqFastTypeQIssue.index,amount. rewrite (offset _ _ H M _ X). lia.
   - destruct (advance _ _ _ _ _ _ _ L C A W U t ltac:(lia)) as [X V].
     pose proof (RobTally.range (StqFastTypeQCursor.enabled (fst (s t))) 8%nat) as R.
     unfold amount,StqFastTypeQCursor.total,StqFastTypeQCursor.count. unfold q. lia. }
 induction T as [|t B IH];intros S0 M.
 - rewrite (MemReadyRing.membership _ _ H p Q),Z.ltb_lt in M. exact M.
 - pose proof (WbRobRetained.prefix _ _ _ _ (S t) L K) as P.
   destruct (Frame.at_edge _ _ _ _ P) as [e E].
   rewrite (MemReadyRing.membership _ _ E p Q),Z.ltb_lt in M.
   destruct (G t ltac:(lia)) as [X Y].
   destruct (proj1 (proj2 C) t ltac:(lia)) as [R [F _]].
   apply (IH ltac:(lia) (fun u Z0=>S0 u ltac:(lia))).
   destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ P)) as [f V].
   rewrite (MemReadyRing.membership _ _ V p Q),Z.ltb_lt.
   exact (StqFastTypeQRewind.previous _ _ _ _ q p P R F X Y (proj2 U t ltac:(lia)) Q (S0 t ltac:(lia)) M).
Qed.
End StqFastTypeQRewindHistory.
