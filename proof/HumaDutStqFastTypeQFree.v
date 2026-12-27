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
From Huma Require Import HumaDutStqFastTypeQSend HumaDutStqFastTypeQHit HumaDutStqFastTypeQRank HumaDutStqFastTypeQOwners HumaDutStqFastTypeQCursor HumaDutLdOwnerClass HumaDutLdOwnerShift HumaDutRobDoneEnqueue HumaDutRobDoneOffers.
From Huma Require Import HumaDutStqFastTypeQGrant HumaDutStqFastTypeQReverse HumaDutRobDoneSend HumaDutMemReadyRing.
From Huma Require Import HumaDutStqFastTypeQRoom HumaDutMemReadyStore.
Module StqFastTypeQFree.
Import StqFastTypeQCursor.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Hypothesis B:MemReadyRing.count st<=64.
Lemma limit : MemReadyRing.count st+total st <= 64.
Proof.
 pose proof (MemReadyRing.size _ _ H) as N.
 destruct (Z_le_gt_dec (MemReadyRing.count st+total st) 64);[assumption|].
 destruct (RobEnqueue.onto (enabled st) 8%nat (64-MemReadyRing.count st) ltac:(unfold total,count in *;lia))
  as [i [I [V C]]].
 destruct (StqFastTypeQRoom.issued _ _ H _ I V) as (b&A&W&Y&F).
 pose proof (RobTally.range (enabled st) i).
 unfold StqFastTypeQRoom.free in F. rewrite Z.mod_small in F by lia. lia.
Qed.
Definition delta q:=(q-SqCursor.head st) mod 64.
Lemma offset r : 0<=r<total st ->
 delta ((start st+r) mod 64) = MemReadyRing.count st+r.
Proof.
 intro R. pose proof limit. pose proof (MemReadyRing.size _ _ H).
 change ((((SqCursor.head st+MemReadyRing.count st) mod 64+r) mod 64+ -SqCursor.head st) mod 64
   = MemReadyRing.count st+r).
 rewrite (Z.add_mod_idemp_l (SqCursor.head st+MemReadyRing.count st) r), Z.add_mod_idemp_l by lia.
 replace (SqCursor.head st+MemReadyRing.count st+r+ -SqCursor.head st) with (MemReadyRing.count st+r) by lia.
 apply Z.mod_small. lia.
Qed.
Theorem exact_range q : 0<=q<64 ->
 (SqNextControl.fresh st q=true <-> MemReadyRing.count st<=delta q<MemReadyRing.count st+total st).
Proof.
 intro Q. split.
 - intro X. destruct (StqFastTypeQReverse.selected _ _ H _ Q X) as (i&I&V&P).
   pose proof (RobTally.range (enabled st) i) as R.
   pose proof (RobEnqueue.ordered (enabled st) i 8%nat I V) as T.
   rewrite <-P. unfold StqFastTypeQReverse.pos.
   rewrite offset;unfold count,total in *;unfold count in *;lia.
 - intro X. pose proof (assigned _ _ H (delta q-MemReadyRing.count st) ltac:(lia)) as A.
   change (SqNextControl.fresh st (((SqCursor.head st+MemReadyRing.count st) mod 64+
       ((q-SqCursor.head st) mod 64-MemReadyRing.count st)) mod 64)=true) in A.
   rewrite Z.add_mod_idemp_l in A by lia.
   replace (SqCursor.head st+MemReadyRing.count st+((q-SqCursor.head st) mod 64-MemReadyRing.count st))
     with (SqCursor.head st+(q-SqCursor.head st) mod 64) in A by lia.
   rewrite Z.add_mod_idemp_r in A by lia. replace (SqCursor.head st+(q-SqCursor.head st)) with q in A by lia.
   rewrite (Z.mod_small q _ Q) in A. exact A.
Qed.
Theorem protected q : 0<=q<64 -> MemReadyStore.live st q=true -> SqNextControl.fresh st q=false.
Proof.
 intro Q. rewrite (MemReadyRing.membership _ _ H _ Q),Z.ltb_lt. intro X.
 destruct (SqNextControl.fresh st q) eqn:W;[|reflexivity].
 apply (exact_range q Q) in W. unfold delta in *. lia.
Qed.
End Logic.
End StqFastTypeQFree.
