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
From Huma Require Import HumaDutStateNextFresh HumaDutStateNextInput HumaDutRobMask HumaDutExMulMask.
From Huma Require Import HumaDutStateNextGrant HumaDutWbRobMask.
From Huma Require Import HumaDutStateNextMuxTree HumaDutStateNextOnehot HumaDutStateNextMerge
 HumaDutStateNextMap HumaDutTrapLogic HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutStateNextMux HumaDutStateNextArray HumaDutStateNextWindow HumaDutStateNextDepth.
From Huma Require Import HumaDutResetOffers HumaDutResetDispatch HumaDutResetRename HumaDutArbBus HumaDutNpcNextCache HumaDutRobDoneOffers HumaDutRobDoneSpan HumaDutRobDoneTally HumaDutCsrIrq.
From Huma Require Import HumaDutCsrPathFreeOffer HumaDutStateNextPriority HumaDutStateNextBalance.
From Huma Require Import HumaDutCsrPathFreeValid HumaDutCsrPathFreeBlock.
From Huma Require Import HumaDutCsrPathFreeBits HumaDutCsrPathFreeOrigin HumaDutGprPermitFlow.
From Huma Require Import HumaDutCsrPathFreeReq HumaDutStateNextExclusive HumaDutCsrPathFreeTag.
From Huma Require Import HumaDutCsrPathFreeFire HumaDutStateNextPushRank.
From Huma Require Import HumaDutCsrPathFreeSum HumaDutExDivTrace HumaDutStateNextPushSpan HumaDutStateNextPushIndex HumaDutStateNextPoolHistory HumaDutStateNextSeed HumaDutCsrPathFreeZero.
From Huma Require Import HumaDutCsrPathFreeHead HumaDutCsrPathFreeRetire HumaDutCsrPathFreeOrigin HumaDutStateNextRetiredTag.
From Huma Require Import HumaDutCsrPathFreeSnapshot HumaDutSpecClock HumaDutSpecCheckpoint
 HumaDutSpecRegister HumaDutCsrPathFreeHole HumaDutCsrPathFreeGuard HumaDutStateNextPushEvent HumaDutStateNextReusedTag HumaDutWbRobNonzero.
From Huma Require Import HumaDutCsrPathFreeClaim HumaDutCsrPathFreeCursor HumaDutCsrPathFreeRecover.
From Huma Require Import HumaDutCsrPathFreeBudget HumaDutCsrPathFreeFire HumaDutCsrPathOldRelease
 HumaDutCsrPathOldLaunch HumaDutCsrPathOldMaintain HumaDutCsrPathOldSwitch HumaDutCsrPathOldLookup
 HumaDutSpecTimeline HumaDutSpecSwitch.
From Huma Require Import HumaDutCsrPathExtraRat HumaDutStateNextBundlePins HumaDutStateNextBundle
 HumaDutStateNextTag HumaDutGprPermit.
From Huma Require HumaStoreChecker.
From Huma Require Import HumaDutCsrPathExtraTag HumaDutStateNextPriority HumaDutStateNextCondition.
Module CsrPathIqRatFlow.
Import CsrPathExtraRat StateNextRat StateNextStep.
Definition snapshot (s:nat->IFF) j r := rename (fst(s (Nat.pred j))) r.
Definition read (s:nat->IFF) j i r :=
 let st:=fst(s j) in
 match find (hit st r) (newest i) with
 | None=>snapshot s j r
 | Some l=>Prf.preg st l
 end.
Lemma step s j i r :
 read s j (S i) r=
 if hit (fst(s j)) r i then Prf.preg (fst(s j)) i else read s j i r.
Proof. unfold read. cbn [newest find]. destruct (hit _ _ _);reflexivity. Qed.
Lemma same d st r i:observed d st -> 0<r<32 -> (i<=8)%nat ->
 find (hit st r) (newest i)=find (StateNextCondition.hit st r) (newest i).
Proof.
 intros H B I. induction i as [|i IH];[reflexivity|]. cbn [newest find].
 rewrite (StateNextPriority.hit_ok _ _ H i r ltac:(lia) B).
 unfold hit at 1. rewrite <- (Reclaim.permission _ _ H i ltac:(lia)).
 rewrite (IH ltac:(lia)). reflexivity.
Qed.
Lemma current init env s j r:
 DutTrace.legal init env s (S j) -> 0<r<33 ->
 snapshot s (S(S j)) r=if ExDivTrace.rst env (S j) then read s (S j) 8 r else r.
Proof.
 intros L R. destruct (MatchDecodeBus.reset _ _ _ _ L) as (d&H&T).
 unfold snapshot at 1. cbn [Nat.pred]. change (ExDivTrace.rst env (S j)) with (MatchDecodeBus.powered (env (S j))).
 destruct (MatchDecodeBus.powered _) eqn:K.
 2:{ unfold rename,pick,bundle. cbn [offset key]. rewrite (StateNextTimeline.reset_bus _ _ H T).
     destruct (Z.eq_dec r 32) as [->|D];[reflexivity|]. change (SpecSwitch.slice StateNextBundlePins.reset_map r=r).
     exact (SpecTimeline.reset_value r ltac:(lia)). }
 destruct (Z.eq_dec r 32) as [->|D].
 - rewrite (CsrPathExtraTag.extract _ _ H T),(CsrPathExtraRat.arch _ _ H),(CsrPathExtraTag.capture _ _ _ _ L).
   reflexivity.
 - destruct (proj1 (StateNextTimeline.all_registers r) ltac:(lia)) as (y&Y&Z).
   unfold read. rewrite (same _ _ r 8 H ltac:(lia) ltac:(lia)),<-Z.
   rewrite (StateNextOverwrite.rat _ _ _ _ _ L (StateNextRetiredTag.run _ _ _ _ L K) Y),
     (StateNextRat.physical_next _ _ _ _ _ L Y). reflexivity.
Qed.
Lemma reset_map init env s r:
 DutTrace.legal init env s O -> 0<r<33 -> snapshot s 1 r=r.
Proof.
 intros L R. destruct (MatchDecodeBus.reset _ _ _ _ L) as (d&H&T).
 rewrite (GprPermit.reset0 _ _ _ _ L) in T.
 unfold snapshot,rename,pick,bundle. cbn [Nat.pred offset key]. rewrite (StateNextTimeline.reset_bus _ _ H T).
 destruct (Z.eq_dec r 32) as [->|D];[reflexivity|]. change (SpecSwitch.slice StateNextBundlePins.reset_map r=r).
 exact (SpecTimeline.reset_value r ltac:(lia)).
Qed.
End CsrPathIqRatFlow.
