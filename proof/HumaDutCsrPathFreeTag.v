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
Module CsrPathFreeTag.
Import StateNextGrant StateNextMuxTree StateNextMux.
Definition pick st i h := took st h i && flag st (id (available (line h))).
Fixpoint covers tr h:=match tr with
 | Leaf _ _ k=>Nat.eqb k h
 | Join _ a b=>covers a h || covers b h end.
Lemma all i h:(i<8)%nat -> (h<8)%nat -> covers (path i) h=true.
Proof.
 intros I J.
 assert (A:forallb (fun i=>forallb (fun h=>covers (path i) h) (seq 0 8)) (seq 0 8)=true)
   by (vm_compute;reflexivity).
 rewrite forallb_forall in A. specialize (A i ltac:(apply in_seq;lia)).
 apply (proj1 (forallb_forall _ _) A). apply in_seq;lia.
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma unique i h x : (i<8)%nat -> (h<8)%nat -> pick st i h=true -> candidate_value st i x ->
 Z.lor x (tag st h)=tag st h.
Proof.
 intros I J P [->|(m & M & T & _ & ->)];[reflexivity|].
 apply andb_true_iff in P as [U _].
 rewrite (StateNextOnehot.unique _ _ H m h i M J I T U). apply Z.lor_diag.
Qed.
Lemma select tr i h : (i<8)%nat -> (h<8)%nat -> pick st i h=true ->
 checked (row_at cells) i tr -> covers tr h=true ->
 good d st 7 (op (root tr)) (tag st h).
Proof.
 intros I J P. induction tr as [o s k|o a X b Y].
 - intros (K & T & U & D) A. apply Nat.eqb_eq in A. subst k.
   pose proof (admitted _ _ H _ _ _ I J U) as E. fold (pick st i h) in E. rewrite P in E.
   exact (StateNextMerge.masked_pin _ _ H o (op (window h)) (op s) (tag st h) true D
      (PhysicalPc.get d st H (id (window h)) 7 (ReadZero.page (window h)) (idx (window h)) T) E).
 - intros (D & L & R) C. apply orb_true_iff in C as [C|C].
   + destruct (run _ _ H _ _ I R) as (y&B&V).
     pose proof (proj1 (merge _ _ H i o (root a) (root b) _ _ D (X L C) B I
       (or_intror (ex_intro _ h (conj J (conj (proj1 (proj1 (andb_true_iff _ _) P))
           (conj (proj2 (proj1 (andb_true_iff _ _) P)) eq_refl))))) V)) as G.
     rewrite Z.lor_comm,(unique _ _ _ I J P V) in G. exact G.
   + destruct (run _ _ H _ _ I L) as (x&A&V).
     pose proof (proj1 (merge _ _ H i o (root a) (root b) _ _ D A (Y R C) I V
       (or_intror (ex_intro _ h (conj J (conj (proj1 (proj1 (andb_true_iff _ _) P))
           (conj (proj2 (proj1 (andb_true_iff _ _) P)) eq_refl))))))) as G.
     rewrite (unique _ _ _ I J P V) in G. exact G.
Qed.
Theorem selected i h : (i<8)%nat -> (h<8)%nat -> pick st i h=true ->
 Z.of_nat h<StateNextDepth.depth st<128 /\
 StateNextInput.alloc st i=StateNextArray.data st (StateNextWindow.address st h).
Proof.
 intros I J P. destruct (correct i I) as [Q R]. split.
 - exact (StateNextDepth.in_range _ _ H _ J (proj2 (proj1 (andb_true_iff _ _) P))).
 - unfold StateNextInput.alloc. rewrite <-Q. rewrite <- (StateNextWindow.selected _ _ H _ J).
   exact (MatchFtqBus.same _ _ _ _ _ (select _ _ _ I J P R (all _ _ I J))).
Qed.
End Circuit.
End CsrPathFreeTag.
