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
From Huma Require Import HumaDutCsrPathOldLaunch HumaDutCsrPathOldRelease HumaDutCsrPathWawMerge HumaDutCsrPathWawPins HumaDutWbRobNonzero.
Module CsrPathWawReady.
Import ResetOffers CsrPathFreeOffer CsrPathFreeBlock.
Lemma ordered:forallb (fun z=>forallb (fun i=>
 let x:=blocked (Z.of_nat z) in Z.testbit x (Z.of_nat i) ||
 forallb (fun j=>negb (Z.testbit x (Z.of_nat j))) (seq 0 i)) (seq 0 8)) (seq 0 256)=true.
Proof. vm_compute;reflexivity. Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma permission i:(i<8)%nat -> flag st (id (lp (item i)))=
 negb (Z.testbit (word st 176929) (Z.of_nat i)).
Proof.
 intro I. set (t:=Tap 176929 8 (Some (Z.of_nat i)) 521 278).
 destruct (good_tap _ _ H 1 t ltac:(lia) ltac:(split;[vm_compute;auto|unfold t;cbn [offset size];lia])) as [B T].
 rewrite <-Reclaim.extract by lia. change (flag st (id (lp (item i)))=negb (Bus.pick st 1 t=?1)).
 apply (ReadRoute.bit_value d st (id (lp (item i)))).
 apply (compute _ _ H _ _ _ _ _ _ (CsrPathFreeBlock.pins i I)).
 change (ev d st (RV.resize 1 (VExprUniOp VUniNeg (RV.resize 1 (tap_expr 1 t))))=value 1 (Z.b2z (negb (Bus.pick st 1 t=?1)))).
 unfold ev,RV.resize,RV.cast in T |- *. cbn [evalExpr]. rewrite T.
 destruct (bool1 _ B) as [b W]. rewrite W. destruct b;reflexivity.
Qed.
Lemma earlier i j:(i<8)%nat -> (j<i)%nat -> flag st (id (lp (item i)))=true ->
 flag st (id (lp (item j)))=true.
Proof.
 intros I J. rewrite (permission _ I),(permission j ltac:(lia)).
 pose proof (PhysicalPc.get _ _ H 176859 8 507 206 ltac:(vm_compute;auto)) as G.
 pose proof (CsrPathFreeBlock.mask _ _ H _ G) as U. rewrite (MatchFtqBus.same _ _ _ _ _ U).
 pose proof (proj1 G) as B. set (z:=word st 176859) in *.
 pose proof (proj1 (forallb_forall _ _) ordered (Z.to_nat z) ltac:(apply in_seq;lia)) as X.
 apply forallb_forall with (x:=i) in X;[|apply in_seq;lia]. cbv zeta in X. rewrite Z2Nat.id in X by lia.
 intros N. apply negb_true_iff in N. rewrite N in X. cbn [orb] in X.
 apply forallb_forall with (x:=j) in X;[exact X|apply in_seq;lia].
Qed.
End Run.
Lemma ready init env s t i p:
 DutTrace.legal init env s (S t) -> RobEnqueue.active (fst(s(S t))) i ->
 CsrPathOldLaunch.window env s t i p -> flag (fst(s p)) (id (lp (item i)))=true.
Proof.
 intros L [I A] W. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj1 (proj1 (RobOffers.eligible _ _ H _ I A))) as D.
 clear H A d. induction t as [|t IH];destruct W as (T&P&R&X&F&Y);[lia|].
 pose proof (CsrPathFreeOffer.step _ _ _ _ _ L I D) as Z. cbv zeta in Z.
 pose proof (DutEdge.previous _ _ _ _ L) as G.
 destruct (Nat.eq_dec p (S t)) as [->|N].
 - rewrite R in Z. exact (proj2 Z).
 - rewrite (proj2 (Y (S t) ltac:(lia))) in Z.
   apply (IH G);[|exact Z]. split;[lia|]. refine (conj P (conj R (conj X (conj F _)))).
   intros q J. apply Y;lia.
Qed.
End CsrPathWawReady.
