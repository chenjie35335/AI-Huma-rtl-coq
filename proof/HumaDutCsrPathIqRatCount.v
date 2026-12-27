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
Module CsrPathIqRatCount.
Import CsrPathIqRatFlow StateNextPushPayload.
Definition unit_at (v x:Z) := if x=?v then 1 else 0.
Fixpoint tally (f:Z->Z) v n :=
 match n with O=>0 | S i=>tally f v i+unit_at v (f (Z.of_nat (S i))) end.
Lemma ext f g v n :
 (forall r,0<r<=Z.of_nat n -> f r=g r) -> tally f v n=tally g v n.
Proof.
 induction n;intro E;[reflexivity|]. cbn [tally].
 rewrite IHn by (intros;apply E;lia). rewrite E by lia. reflexivity.
Qed.
Lemma positive f v n :
 0<=tally f v n /\ (forall r,0<r<=Z.of_nat n -> f r=v -> 0<tally f v n).
Proof.
 induction n as [|n [B P]];[cbn [tally];split;[lia|intros;lia]|].
 cbn [tally]. unfold unit_at.
 destruct (Z.eqb_spec (f (Z.of_nat (S n))) v) as [X|X];split;try lia.
 intros r R U. assert (r<>Z.of_nat (S n)) by congruence. specialize (P r ltac:(lia) U). lia.
Qed.
Lemma identity v n:0<v -> tally (fun r=>r) v n=if v<=?Z.of_nat n then 1 else 0.
Proof.
 intro V. induction n as [|n IH];cbn [tally];unfold unit_at.
 - destruct (Z.leb_spec v (Z.of_nat O));lia.
 - rewrite IH. destruct (Z.leb_spec v (Z.of_nat n)),(Z.leb_spec v (Z.of_nat (S n))),
     (Z.eqb_spec (Z.of_nat (S n)) v);lia.
Qed.
Lemma adjust f g v n d x:0<d<=Z.of_nat n ->
 (forall r,0<r<=Z.of_nat n -> g r=if d=?r then x else f r) ->
 tally g v n=tally f v n+unit_at v x-unit_at v (f d).
Proof.
 induction n as [|n IH];intros B E;[lia|]. cbn [tally].
 rewrite E by lia. destruct (Z.eqb_spec d (Z.of_nat (S n))) as [->|D].
 - rewrite (ext g f v n).
   + lia.
   + intros r R. rewrite E by lia. rewrite (proj2 (Z.eqb_neq (Z.of_nat (S n)) r) ltac:(lia));reflexivity.
 - rewrite IH by (first [lia|intros;apply E;lia]). lia.
Qed.
Definition accurate (s:nat->IFF) j :=
 let st:=fst(s j) in forall i,(i<8)%nat -> Reclaim.enabled st i=true ->
 0<Dest.dest st i<33 /\ released st i=read s j i (Dest.dest st i).
Lemma delta s j i v: accurate s j -> (i<8)%nat ->
 let f:=read s j i in let g:=read s j (S i) in let st:=fst(s j) in
 CsrPathRefVolume.state st i v=tally f v 32 ->
 CsrPathRefVolume.state st (S i) v=tally g v 32.
Proof.
 intros A I f g st E. rewrite CsrPathRefVolume.step,E.
 destruct (Reclaim.enabled st i) eqn:B.
 - destruct (A _ I B) as [D W]. fold st f in D,W. rewrite W.
   rewrite (adjust f g v 32 (Dest.dest st i) (Prf.preg st i) ltac:(lia)).
   + unfold unit_at. destruct (Prf.preg st i=?v),(f (Dest.dest st i)=?v);lia.
   + intros r R. unfold g. rewrite step. unfold CsrPathExtraRat.hit. fold st. rewrite B. reflexivity.
 - rewrite Z.add_0_r,Z.add_0_r. apply ext. intros r R. unfold g. rewrite step.
   unfold CsrPathExtraRat.hit. fold st. rewrite B. reflexivity.
Qed.
Lemma series s j n v: accurate s j -> (n<=8)%nat ->
 StateNextCounterPort.count (fst(s j)) v=tally (snapshot s j) v 32 ->
 CsrPathRefVolume.state (fst(s j)) n v=tally (read s j n) v 32.
Proof.
 intros A B C. induction n;[rewrite CsrPathRefBudget.at_start;exact C|].
 exact (delta s j n v A ltac:(lia) (IHn ltac:(lia))).
Qed.
End CsrPathIqRatCount.
