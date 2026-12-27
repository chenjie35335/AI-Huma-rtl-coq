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
From Huma Require Import HumaDutCsrPathIqRatFlow HumaDutCsrPathRefEdge HumaDutCsrPathRefVolume
 HumaDutCsrPathRefBudget HumaDutCsrPathRefPins HumaDutStateNextCounterPort HumaDutStateNextPushPayload.
From Huma Require Import HumaDutCsrPathIqRatCount HumaDutCsrPathRefConserve
 HumaDutStqFastMap HumaDutStqDataArch HumaDutStateNextLocal.
From Huma Require Import HumaDutCsrPathIqRatExact HumaDutCsrPathIqRatOld HumaDutCsrPathIqRatWriter
 HumaDutCsrPathIqVersionCurrent HumaDutCsrPathIqVersion HumaDutStqFastTypeQBDVersion
 HumaDutStqDataVersion HumaDutCsrPathRefReach HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBUnited.
From Huma Require Import HumaDutCsrPathIqDependency HumaDutCsrPathIqSampled.
From Huma Require Import HumaDutCsrPathIqAmoTrace.
Module CsrPathIqRatAlign.
Import CsrPathIqRatFlow CsrPathIqRatCount StqFastTypeQBDVersion.
Lemma version init env s j i r :
 DutTrace.legal init env s (S j) -> (i<8)%nat -> 0<r<32 ->
 read s (S j) i r=snd (StqDataVersion.version (fst(s(S j))) (S j) i r).
Proof.
 intros L I B. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 rewrite CsrPathIqVersionCurrent.selected,(StqFastMap.architectural _ _ _ _ _ L B),(StateNextLocal.new_tag _ _ _ _ _ L B).
 unfold read. rewrite (same _ _ r i H B ltac:(lia)). reflexivity.
Qed.
Definition sampled_path env s k :=
 forall j,(0<j<k)%nat -> ExDivTrace.rst env j=true ->
 let st:=fst(s j) in
 forall i,(i<8)%nat -> Reclaim.enabled st i=true ->
 forall t m p, CsrPathOldRelease.launched env s j i t m p ->
 let r:=Dest.dest st i in
 (r<32 /\ CsrPathIqDependency.source env s j i r p m) \/
 read_at (fst(s p)) m r=read s j i r.
Definition aligned env s k :=
 sampled_path env s k \/
 (StqFastTypeQPlain.no_atomic s k /\ StqFastTypeQBUnited.pending env s k).
Theorem automatic init env s k :
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k -> StqFastTypeQBUnited.pending env s k ->
 sampled_path env s k.
Proof.
 intros L N P [|j] J R;[lia|]. cbv zeta. intros i I E t m p A.
 pose proof (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia)) as U.
 assert (N0:StqFastTypeQPlain.no_atomic s (S j)) by (intros a b V;apply N;lia).
 destruct (CsrPathIqRatWriter.evidence _ _ _ _ _ U I E) as (B&x&b&v&W&RD&_).
 pose proof (CsrPathIqAmoTrace.ordinary _ _ _ _ _ _ _ _ U N0 W) as Ex.
 cbv zeta in *. assert (B0:0<Dest.dest (fst(s (S j))) i<32) by (rewrite RD in *;lia).
 left. split;[exact (proj2 B0)|]. left.
 pose proof (proj1 (CsrPathIqSampled.sampled _ _ _ _ _ _ _ _ U A)) as WR.
 exact (CsrPathIqDependency.automatic _ _ _ _ _ _ _ _ U N0 ltac:(intros a V;apply P;lia)
   (CsrPathIqSampled.position _ _ _ _ _ U I E) WR ltac:(lia) B0).
Qed.
Lemma accurate_at init env s k j :
 DutTrace.legal init env s k -> aligned env s k -> (0<j<k)%nat ->
 ExDivTrace.rst env j=true -> accurate s j.
Proof.
 destruct j as [|j];[lia|]. intros L G J P i I A.
 pose proof (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia)) as U.
 destruct (CsrPathIqRatWriter.evidence _ _ _ _ _ U I A) as (B&t&m&p&D&RD&V).
 split;[exact B|]. rewrite V.
 assert (G0:sampled_path env s k) by (destruct G as [G|[N T]];[exact G|exact (automatic _ _ _ _ L N T)]).
 pose proof (G0 _ J P _ I A _ _ _ D) as C.
 pose proof (proj1 (CsrPathIqSampled.sampled _ _ _ _ _ _ _ _ U D)) as WR.
 destruct D as [T [W R]]. pose proof (proj1 (proj1 T)) as Time.
 pose proof (proj1 W) as Pos.
 pose proof (CsrPathIqRatOld.old _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S t) U ltac:(lia))
   (proj1 (proj2 T)) W ltac:(rewrite <- RD;exact B)) as Old.
 rewrite Old,<-RD.
 destruct C as [[R0 M]|Direct];[|exact Direct].
 assert (X:0<Dest.dest (fst(s(S j))) i<32) by exact (conj (proj1 B) R0).
 rewrite (version _ _ _ _ _ _ U I X).
 exact (CsrPathIqVersion.sound _ _ _ _ i _ p m U (StateNextRetiredTag.run _ _ _ _ U P)
   ltac:(lia) X ltac:(lia) (CsrPathIqDependency.resolve _ _ _ _ _ _ _ _ U
     (CsrPathIqSampled.position _ _ _ _ _ U I A) WR ltac:(lia) X M)).
Qed.
Definition no_wrap env s k :=
 (forall j,(0<j<k)%nat -> ExDivTrace.rst env j=true ->
    forall v,0<v<128 -> CsrPathRefEdge.refs (fst(s j)) v 8<8) \/
 (StqFastTypeQPlain.no_atomic s k /\ StqFastTypeQBUnited.pending env s k /\ CsrPathRefReach.guards env s k).
Theorem history init env s k : DutTrace.legal init env s k -> aligned env s k ->
 no_wrap env s k -> CsrPathIqRatExact.history env s k.
Proof.
 intros L G W j J P. split;[exact (accurate_at _ _ _ _ _ L G J P)|].
 destruct W as [W|(N&A&H)];[exact (W j J P)|].
 intros v V. exact (proj2 (CsrPathRefReach.established _ _ _ _ L N A H j J P) v ltac:(lia)).
Qed.
Theorem counted init env s k :
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k -> StqFastTypeQBUnited.pending env s k ->
 CsrPathRefReach.guards env s k -> CsrPathIqRatExact.history env s k.
Proof.
 intros L N P G. exact (history _ _ _ _ L (or_intror (conj N P)) (or_intror (conj N (conj P G)))).
Qed.
End CsrPathIqRatAlign.
