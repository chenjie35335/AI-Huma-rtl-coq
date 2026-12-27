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
From Huma Require Import HumaDutStateNextPriority HumaDutStateNextChoose HumaDutMoveTree.
From Huma Require Import HumaDutSpecZero HumaDutSpecFlush HumaDutSpecTimeline HumaDutSpecCheckpoint
 HumaDutSpecAnchor HumaDutSpecMap HumaDutSpecLast HumaDutWbRobRetained.
From Huma Require Import HumaDutSpecBank0 HumaDutSpecChoose HumaDutSpecRegister HumaDutSpecRestore HumaDutSpecSnapshot HumaDutSpecClock HumaDutMoveSample HumaDutGprPermitPins HumaDutStateNextPriority.
Import StateNextMap MatchTree.
From Huma Require Import HumaDutSpecSavePins.
Import SpecSavePins.
From Huma Require Import HumaDutSpecSaveWires HumaDutSpecSavePort.
From Huma Require HumaStoreChecker.
From Huma Require Import HumaDutStateNextExclusive HumaDutResultCheck HumaDutResult.
From Huma Require Import HumaDutCsrPathFreeChoice HumaDutCsrPathSnapSelect.
From Huma Require Import HumaDutCsrPathSnapPins HumaDutStateNextCount HumaDutStateNextCounter
 HumaDutStateNextBalance HumaDutStateNextCounterPort HumaDutStateNextReusedTag HumaDutStateNextPushIndex.
From Huma Require Import HumaDutCsrPathRefPins HumaDutRobDoneTally HumaDutRobDoneDispatch HumaDutRobDoneCursor HumaDutExDivTrace.
From Huma Require Import HumaDutCsrPathRefEdge HumaDutStateNextPushPayload HumaDutCsrPathFreeClaim.
From Huma Require Import HumaDutCsrPathRefVolume HumaDutCsrPathFreeBudget HumaDutCsrPathSnapRepair.
From Huma Require Import HumaDutCsrPathRefBudget HumaDutStqFastTypeQBUnited HumaDutStqFastTypeQPlain
 HumaDutCsrPathSnapInvariant HumaDutCsrPathExtraTag.
From Huma Require Import HumaDutCsrPathRefLocal HumaDutStateNextPoolHistory HumaDutStateNextPushEvent.
From Huma Require Import HumaDutCsrPathRefGap HumaDutCsrPathMarkerOrigin.
From Huma Require Import HumaDutCsrPathRefSeed HumaDutCsrPathLimitArrival HumaDutCsrPathOldRelease.
Module CsrPathRefBound.
Import CsrPathRefEdge CsrPathRefVolume CsrPathFreeClaim CsrPathRefSeed StateNextPushPayload CsrPathExtraTag.
Definition aligned env s j:=
 forall i,(i<8)%nat -> let st:=fst(s j) in Reclaim.enabled st i=true -> RobFlags.on st i 87=true ->
 Prf.preg st i<>released st i ->
 forall t m p,CsrPathOldRelease.launched env s j i t m p ->
 StateNextInput.elim (fst(s p)) m=true ->
 refs st (Prf.preg st i) i<=CsrPathLimitArrival.bound (fst(s p)) (Prf.preg st i) m.
Definition not_all st:=
 forall v,0<=v<128 -> StateNextCounterPort.count st v=0 ->
 exists i,(i<8)%nat /\ (Reclaim.enabled st i=false \/ released st i<>v \/ Prf.preg st i=v).
Section Run.
Variables init:State.
Variables (env:nat->State) (s:nat->IFF) (k:nat).
Hypothesis L:DutTrace.legal init env s (S k).
Let st:=fst(s(S k)).
Lemma begin_refs v:0<=v<128 -> 0<=refs st v O<8.
Proof.
 intro B. change (0<=state st O v<8). rewrite CsrPathRefBudget.at_start.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj1 (CsrPathRefEdge.current _ _ (Z.to_nat v) H ltac:(lia))) as V.
 rewrite Z2Nat.id in V by lia. exact V.
Qed.
Lemma low v:0<=v<128 -> not_all st -> forall n,(n<=8)%nat -> -8<refs st v n.
Proof.
 intros V N. pose proof (begin_refs v V) as P.
 assert (B:forall n,(n<=8)%nat -> refs st v O-Z.of_nat n<=refs st v n).
 { induction n;intro Z;[lia|].
   pose proof (step st n v) as W. unfold state in W. specialize (IHn ltac:(lia)).
   destruct (Reclaim.enabled st n),(Prf.preg st n=?v),(released st n=?v);lia. }
 intros n H. destruct (Z.eq_dec (refs st v O) 0) as [Q|Q];[|pose proof (B n H);lia].
 change (state st O v=0) in Q. rewrite CsrPathRefBudget.at_start in Q.
 destruct (N v V Q) as (i&I&A).
 destruct (Nat.le_gt_cases n i);[pose proof (B n H);lia|].
 assert (D:forall p,(i<p<=8)%nat -> 1-Z.of_nat p<=refs st v p).
 { induction p;intros Z;[lia|].
   pose proof (step st p v) as W. unfold state in W.
   destruct (Nat.eq_dec p i) as [->|U].
   - pose proof (B i ltac:(lia)).
     destruct A as [A|[A|A]].
     + rewrite A in W. lia.
     + rewrite (proj2 (Z.eqb_neq _ _) A) in W. destruct (Reclaim.enabled st i),(Prf.preg st i=?v);lia.
     + rewrite A,Z.eqb_refl in W. destruct (Reclaim.enabled st i),(released st i=?v);lia.
   - specialize (IHp ltac:(lia)). destruct (Reclaim.enabled st p),(Prf.preg st p=?v),(released st p=?v);lia. }
 specialize (D n ltac:(lia));lia.
Qed.
Hypothesis S0:separated env s (S k).
Hypothesis T:retiring st.
Hypothesis A:aligned env s (S k).
Lemma fresh i:(i<8)%nat -> alloc st i=true -> refs st (Prf.preg st i) i=0.
Proof. intros I E. exact (empty _ _ _ _ _ L S0 I E (T _ I (proj1 (proj1 (andb_true_iff _ _) E)))). Qed.
Lemma high v:0<=v<128 -> forall n,(n<=8)%nat -> refs st v n<8.
Proof.
 intros V n. induction n;intro Z;[exact (proj2 (begin_refs _ V))|].
 pose proof (step st n v) as W. unfold state in W. specialize (IHn ltac:(lia)).
 destruct (Reclaim.enabled st n) eqn:E;[|lia].
 destruct (Z.eqb_spec (Prf.preg st n) v) as [X|X];[|destruct (released st n=?v);lia].
 destruct (Z.eqb_spec (released st n) v) as [Y|Y];[lia|]. subst v.
 destruct (RobFlags.on st n 87) eqn:R.
 - destruct (CsrPathLimitArrival.retired _ _ _ _ _ L Z E R) as (t&m&p&D&U&_&B).
   pose proof (A n Z E R (not_eq_sym Y) t m p D U) as C. assert (T0:refs st (Prf.preg st n) n<=6) by exact (Z.le_trans _ _ _ C B). lia.
 - pose proof (fresh n Z ltac:(unfold alloc;rewrite E,R;reflexivity));lia.
Qed.
Theorem valid:not_all st -> CsrPathRefLocal.conditions st.
Proof.
 intros N i I E. split;[intro F;rewrite (fresh _ I F);reflexivity|].
 assert (V:0<=released st i<128) by exact (bitSlice_bounds 88 95 (word st (Dest.row i))).
 pose proof (high _ V _ I). pose proof (low _ V N _ I). cbv zeta. lia.
Qed.
End Run.
End CsrPathRefBound.
