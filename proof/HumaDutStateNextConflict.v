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
From Huma Require Import HumaDutStateNextFresh HumaDutStateNextInput HumaDutStateNextSource
 HumaDutStateNextGrant HumaDutStateNextOnehot HumaDutStateNextMuxTree HumaDutStateNextMux
 HumaDutStateNextPending.
From Huma Require Import HumaDutStateNextClaim.
Module StateNextConflict.
Import StateNextOwner StateNextClaim StateNextTimeline StateNextCondition StateNextStep WbRobRetained.
(* A live claim must originate at a concrete rename edge. A second claim
   may be older than the first even when it retires during a pipeline stall. *)
Definition clash env (s:nat->IFF) r a k n :=
  recorded_tag (fst (s k)) n <> a \/
  exists t i p, trace env s k n a t i p /\
    (RobIndex.phy_pending (fst (s k)) n = 0 \/
     StateNextRat.rename (fst (s p)) r = a \/
     exists m n' t' i' p', (p<m<=k)%nat /\
       ((m<S (S t))%nat \/ n<>n') /\
       retired s m r a n' /\ trace env s m n' a t' i' p').
Lemma discover start env s r a k n :
  DutTrace.legal start env s k -> (0<k)%nat -> (n<128)%nat -> 0<r<32 ->
  a<>0 -> a=last_tag env s r k -> StateNextAge.risk env s r a k n ->
  clash env s r a k n.
Proof.
  intros L K N B NZ E D.
  destruct (Z.eq_dec (recorded_tag (fst (s k)) n) a) as [A|A];[right|now left].
  destruct (recorded _ _ _ _ _ _ L K N A NZ) as [t O].
  destruct (claim _ _ _ _ _ _ _ L N NZ O) as (i & p & R).
  exists t,i,p. split;[exact R|].
  destruct R as [T [Q [U [[P [_ [_ [_ On]]]] C]]]].
  assert (F:forall m, quiet env s r m k -> (m<=p)%nat -> StateNextRat.rename (fst (s p)) r=a).
  { intros m Quiet M. rewrite <- (StateNextLocal.new_tag _ _ _ _ _ (prefix _ _ _ _ (S p) L ltac:(lia)) B).
    symmetry. rewrite E. exact (StateNextInvariant.held _ _ _ _ _ p Quiet ltac:(lia)). }
  assert (J:forall t', owner s k n a t' -> t'=t).
  { intros u [v [V _]]. destruct O as [w [W _]]. exact (proj1 (WbRobSource.unique _ _ _ _ _ _ _ V W)). }
  destruct D as [Bad|m u Reset _ Quiet M X|m u M _ Ret Old X Zero Ready|
                    m q u v M Quiet Ret Diff Old Then X|m q u v M Quiet Ret Old X].
  - contradiction.
  - specialize (J _ X). subst u. right;left. apply (F m Quiet).
    destruct (Nat.le_gt_cases m p);[assumption|].
    pose proof (proj1 (On m ltac:(lia))) as G.
    destruct Reset as [_ Reset]. change (sfind 2 (env m)=value 1 0) in Reset.
    unfold MatchDecodeBus.powered,flag,word in G. rewrite Reset in G. discriminate.
  - specialize (J _ X). subst u. left.
    destruct Old as [v [[[Age _] _] _]].
    refine (StateNextPending.stable _ _ _ m k n L N M _ Zero). intros j H. apply Q. lia.
  - specialize (J _ X). subst u. right;right.
    destruct Then as [w [[[Age _] _] _]].
    destruct (claim _ _ _ _ _ _ _ (prefix _ _ _ _ m L M) (retired_bound _ _ _ _ _ Ret) NZ Old) as (h & l & V).
    exists m,q,v,h,l. split;[lia|exact (conj (or_intror Diff) (conj Ret V))].
  - specialize (J _ X). subst u. right. destruct (Nat.le_gt_cases m p);[left;now apply (F m Quiet)|right].
    destruct (claim _ _ _ _ _ _ _ (prefix _ _ _ _ m L ltac:(lia)) (retired_bound _ _ _ _ _ Ret) NZ Old) as (h & l & V).
    exists m,q,v,h,l. split;[lia|exact (conj (or_introl (proj1 M)) (conj Ret V))].
Qed.
Definition failure env (s:nat->IFF) k :=
  exists r n z, 0<r<32 /\ winner (fst (s (S k))) r=None /\
    let st:=fst (s k) in let a:=StateNextRat.rename st r in
    let old:=ArbReplay.replay s a k in let xs:=ArbResults.results st a in
    a<>0 /\ StateNextProducer.issued st n a z /\ z<>old /\
    clash env s r a k n /\ In z xs /\ old<>fold_right Z.lor 0 xs.
Lemma characterize start env s k :
  DutTrace.legal start env s (S k) -> (0<k)%nat ->
  DutTrace.signal (env (S k)) reset_n_id 1 1 ->
  (StateNextAge.collision env s k <-> failure env s k).
Proof.
  intros L K R. split.
  - intros (r & n & z & B & W & NZ & Send & D & Risk & I & X).
    exists r,n,z. split;[exact B|]. split;[exact W|].
    cbv zeta. rewrite <- (StateNextLocal.new_tag _ _ _ _ _ L B).
    exact (conj NZ (conj Send (conj D (conj
      (discover _ _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) K
        (StateNextProducer.bound _ _ _ _ Send) B NZ eq_refl Risk) (conj I X))))).
  - intros (r & n & z & B & W & NZ & Send & D & Risk & I & X).
    apply (proj1 (StateNextAge.collision_iff _ _ _ _ L R)).
    exists r. split;[exact B|]. split;[exact W|].
    cbv zeta. rewrite (StateNextLocal.new_tag _ _ _ _ _ L B).
    split;[exact NZ|]. split;[|exact X]. intro A. rewrite A in I. contradiction.
Qed.
Theorem on_trace start env s j :
  DutTrace.legal start env s j ->
  DutTrace.guarded (fst (s j)) (nth 112 assert_ports (0,0)) <->
  (DutTrace.signal (env j) reset_n_id 1 1 ->
    forall t, S (S (S t)) = j -> DutTrace.signal (env (S (S t))) reset_n_id 1 1 ->
      DutTrace.signal (env (S t)) reset_n_id 1 1 ->
      flag (fst (s (S t))) 89879 = false -> ~ failure env s (S t)).
Proof.
  intro L. rewrite (StateNextAge.on_trace _ _ _ _ L).
  split;intros F R t E U V G D;subst j;apply (F R t eq_refl U V G).
  - exact (proj2 (characterize _ _ _ _ (DutEdge.previous _ _ _ _ L) ltac:(lia) U) D).
  - exact (proj1 (characterize _ _ _ _ (DutEdge.previous _ _ _ _ L) ltac:(lia) U) D).
Qed.
End StateNextConflict.
