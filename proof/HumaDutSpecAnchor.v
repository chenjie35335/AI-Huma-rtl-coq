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
From Huma Require Import HumaDutStateNextCollision HumaDutSpecCommit HumaDutSpecLast.
Module SpecAnchor.
Import SpecTimeline SpecCommit StateNextTimeline.
Definition final_event env s r p q:=(q<=p)%nat /\
 forall u,(q<u<=p)%nat -> SpecTimeline.event env s r u=None.
Lemma unique env s r p q a :
 final_event env s r p q -> SpecTimeline.event env s r q=Some a ->
 SpecLast.matches env s r p a.
Proof.
 intros [B N] Q u z A W Z. destruct (Nat.eq_dec q u) as [->|D];[congruence|].
 destruct (lt_dec q u);[specialize (N u ltac:(lia))|specialize (Z q ltac:(lia))];congruence.
Qed.
Definition sync env (s:nat->IFF) r p j :=
 exists q,final_event env s r p q /\ (q<=j)%nat /\ quiet env s r q j /\
 let st:=fst (s q) in
 (flag st PhysicalGuard.running=true -> flag st 89879=true).
Theorem sound start env s r p j:
 DutTrace.legal start env s j -> 0<r<32 -> sync env s r p j -> SpecLast.matches env s r p (last_tag env s r j).
Proof.
 intros L B (q&T&Q&U&F). cbv zeta in F. rewrite (preserved _ _ _ _ _ Q U).
 apply (unique _ _ _ _ _ _ T). unfold SpecTimeline.event.
 destruct (flag (fst (s q)) PhysicalGuard.running) eqn:Run.
 - rewrite (F eq_refl),(proj2 (Z.eqb_neq r 0) ltac:(lia)). reflexivity.
 - rewrite (SpecCommit.reset env s q r);[reflexivity|]. intro R.
   pose proof (WbRobRetained.prefix _ _ _ _ _ L Q) as P.
   pose proof (StateNextCollision.running _ _ _ _ P (SpecCommit.running _ _ _ _ P R)). congruence.
Qed.
End SpecAnchor.
