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
From Huma Require Import HumaDutSpecMap HumaDutSpecBank HumaDutSpecSwitch HumaDutMoveSample
 HumaDutStateNextBundlePins HumaDutStateNextTimeline HumaDutStateNextTag HumaDutMatchFtqLogic.
From Huma Require Import HumaDutSpecTimeline HumaDutWbRobRetained HumaDutRobDoneCapacity
 HumaDutRobFlags HumaDutPriority HumaDutStateNextCondition.
From Huma Require Import HumaDutSpecCommit HumaDutSpecAnchor HumaDutSpecLink HumaDutSpecLast HumaDutRobDoneHistory.
Module SpecPrior.
Import SpecCommit StateNextTimeline StateNextCondition WbRobRetained.
Definition committed env (s:nat->IFF) r p j :=
 exists q h,(q<=j)%nat /\ quiet env s r q j /\ word (env q) reset_n_id=1 /\
 winner (fst (s q)) r=Some h /\ SpecLink.writer env s q h r p.
Theorem earlier start env s r p j:
 DutTrace.legal start env s (S j) -> DutTrace.signal (env (S j)) reset_n_id 1 1 ->
 RobHistory.redirects env s (S j) -> committed env s r p j ->
 SpecLast.matches env s r p (last_tag env s r j).
Proof.
 intros L R D (q&h&Q&U&F&W&Writer).
 assert (T:word (env (S q)) reset_n_id=1).
 { destruct (Nat.eq_dec q j) as [->|N].
   - unfold word. rewrite (proj2 R). reflexivity.
   - exact (proj1 (U (S q) ltac:(lia))). }
 pose proof (prefix _ _ _ _ (S q) L ltac:(lia)) as P.
 destruct (writes _ _ _ _ _ _ P F T W) as [E V].
 rewrite (preserved _ _ _ _ _ Q U),V.
 refine (SpecLink.same _ _ _ _ _ _ _ _ P E _ (Nat.le_refl h) Writer).
 intros a A. apply D. lia.
Qed.
Definition linked env s r p j :=
 SpecAnchor.sync env s r p j \/ committed env s r p j.
Theorem sound start env s r p j:
 DutTrace.legal start env s (S j) -> DutTrace.signal (env (S j)) reset_n_id 1 1 ->
 RobHistory.redirects env s (S j) -> 0<r<32 -> linked env s r p j ->
 SpecLast.matches env s r p (last_tag env s r j).
Proof.
 intros L R D B [A|A].
 - exact (SpecAnchor.sound _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) B A).
 - exact (earlier _ _ _ _ _ _ L R D A).
Qed.
End SpecPrior.
