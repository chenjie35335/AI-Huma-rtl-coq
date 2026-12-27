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
Module SpecCommit.
Import StateNextTimeline StateNextCondition StateNextStep WbRobRetained.
Definition quiet env (s:nat->IFF) r q j :=
 forall u,(q<u<=j)%nat -> word (env u) reset_n_id=1 /\ winner (fst (s u)) r=None.
Lemma preserved env s r j q:
 (q<=j)%nat -> quiet env s r q j -> last_tag env s r j=last_tag env s r q.
Proof.
 induction j as [|j IH];intros B Q.
 - assert (q=O) by lia. now subst.
 - destruct (Nat.eq_dec q (S j)) as [->|D];[reflexivity|].
   destruct (Q (S j) ltac:(lia)) as [U V].
   change (match rename_event env s r (S j) with
     Some a=>a | None=>last_tag env s r j end=last_tag env s r q).
   unfold rename_event. rewrite U,V. apply IH;[lia|].
   intros u H. apply Q. lia.
Qed.
Lemma running start env s j:
 DutTrace.legal start env s j -> word (env j) reset_n_id=1 ->
 DutTrace.signal (env j) reset_n_id 1 1.
Proof.
 intros L H. destruct (RobCapacity.reset_value _ _ _ _ L) as [b B].
 destruct b;[exact B|]. unfold word in H. rewrite (proj2 B) in H. discriminate.
Qed.
Lemma writes start env s j h r:
 DutTrace.legal start env s (S j) ->
 word (env j) reset_n_id=1 -> word (env (S j)) reset_n_id=1 ->
 winner (fst (s j)) r=Some h ->
 Priority.event (env j) (env (S j)) (fst (s j)) h /\
 last_tag env s r j=Prf.preg (fst (s j)) h.
Proof.
 intros L R T W. pose proof (DutEdge.previous _ _ _ _ L) as P. split.
 - split;[exact (running _ _ _ _ L T)|]. split;[exact (running _ _ _ _ P R)|].
   apply find_some in W as [I A]. assert (B:(h<8)%nat) by (cbn [newest In] in I;intuition lia).
   unfold hit in A. rewrite (RobFlags.on_trace _ _ _ _ _ P B) in A.
   unfold RobFlags.allowed,RobFlags.retire in A. rewrite !andb_true_iff in A.
   apply Z.eqb_eq. tauto.
 - unfold last_tag. cbn [newest latest]. unfold rename_event. rewrite R,W. reflexivity.
Qed.
Lemma reset env s j r:
 word (env j) reset_n_id<>1 -> last_tag env s r j=r.
Proof.
 intro D. unfold last_tag. cbn [newest latest]. unfold rename_event.
 rewrite (proj2 (Z.eqb_neq _ _) D). reflexivity.
Qed.
End SpecCommit.
