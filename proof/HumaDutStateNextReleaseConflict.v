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
From Huma Require Import HumaDutStateNextArray HumaDutStateNextWindow HumaDutStateNextDepth
 HumaDutStateNextConflict.
From Huma Require Import HumaDutStateNextFree HumaDutStateNextExclusive HumaDutStateNextUnique.
From Huma Require Import HumaDutStateNextPoolHistory HumaDutStateNextReuse.
From Huma Require Import HumaDutStateNextRetiredTag HumaDutStateNextAge.
Module StateNextReleaseConflict.
Import WbRobRetained StateNextOwner StateNextInput StateNextFree StateNextClaim StateNextWindow.
Definition pair env (s:nat->IFF) p q i h v :=
 let x:=fst (s p) in let y:=fst (s q) in
 (p=q -> i<>h) /\
 (StateNextReuse.bypassed x v i \/ StateNextReuse.bypassed y v h \/
  exists r l, grant x i v r /\ grant y h v l /\
  let a:=address x r in let b:=address y l in
   ((a=b /\ p<>q /\ StateNextRetiredTag.origin env s p a v /\ StateNextRetiredTag.origin env s q b v) \/
   (a<>b /\ (StateNextRetiredTag.released_from env s p a v \/ StateNextRetiredTag.released_from env s q b v)))).
Definition reset_tag env (s:nat->IFF) r p i a :=
 a=r /\ (StateNextReuse.bypassed (fst (s p)) a i \/
  exists h,grant (fst (s p)) i a h /\
    StateNextRetiredTag.released_from env s p (address (fst (s p)) h) a).
Lemma small_tag start env s k n a t i p r :
 DutTrace.legal start env s k -> trace env s k n a t i p ->
 0<r<32 -> a=r -> reset_tag env s r p i a.
Proof.
 intros L X B R. split;[exact R|].
 destruct (StateNextReuse.route _ _ _ _ _ _ _ _ _ L X) as [I F].
 unfold allocated in F. destruct (elim (fst (s p)) i) eqn:E;[left;now split|right].
 destruct F as [h G]. exists h. split;[exact G|].
 destruct X as [T [_ [_ [[P [U _]] _]]]].
 pose proof (prefix _ _ _ _ p L ltac:(lia)) as LP.
 pose proof (eq_sym (proj2 (proj2 (proj2 (proj2 G))))) as W.
 assert (A:0<=address (fst (s p)) h<128) by (apply Z.mod_pos_bound;lia).
 destruct (StateNextPoolHistory.latest _ _ _ _ _ _ LP (proj1 P) A W) as [q Q].
 destruct (StateNextRetiredTag.release_or_reset _ _ _ _ _ _ _ LP U A Q) as [(m & _ & _ & Y)|Z];[|exact Z].
 destruct (_<?_) in Y;lia.
Qed.
Definition clash env (s:nat->IFF) r a k n :=
 recorded_tag (fst (s k)) n <> a \/
 exists t i p, trace env s k n a t i p /\
  (RobIndex.phy_pending (fst (s k)) n=0 \/ reset_tag env s r p i a \/
   exists m n' t' i' q, (m<=k)%nat /\ ((m<S (S t))%nat \/ n<>n') /\
   retired s m r a n' /\ trace env s m n' a t' i' q /\ pair env s p q i i' a).
Lemma reduce start env s k r a n:
 DutTrace.legal start env s k -> 0<r<32 -> a<>0 ->
 StateNextConflict.clash env s r a k n -> clash env s r a k n.
Proof.
 intros L B V [Bad|(t & i & p & X & D)];[now left|].
 right. exists t,i,p. split;[exact X|].
 destruct D as [Z|[R|(m & u & v & h & q & M & D & W & Y)]];[now left|right|right;right].
 - pose proof X as [T [_ [_ [[P _] _]]]].
   pose proof (prefix _ _ _ _ (S p) L ltac:(lia)) as LP.
   rewrite <-(StateNextLocal.new_tag _ _ _ _ _ LP B) in R.
   pose proof (StateNextOwner.history _ _ _ _ r (DutEdge.previous _ _ _ _ LP) ltac:(congruence)) as C.
   rewrite R in C. destruct C as [m [M [_ [[_ A]|[_ (u & v & N & W & O)]]]]].
   + left. exact (small_tag _ _ _ _ _ _ _ _ _ _ L X B A).
   + right. destruct (claim _ _ _ _ _ _ _ (prefix _ _ _ _ m L ltac:(lia)) N V O) as (h & q & Y).
     assert (D:(m<S (S t))%nat \/ n<>u) by (left;lia).
     assert (K:(m<=k)%nat) by lia.
     exists m,u,v,h,q. exact (conj K (conj D (conj W (conj Y
       (StateNextRetiredTag.classify _ _ _ _ _ _ _ _ _ _ _ _ _ _ L K V D X Y))))).
 - exists m,u,v,h,q. exact (conj (proj2 M) (conj D (conj W (conj Y
       (StateNextRetiredTag.classify _ _ _ _ _ _ _ _ _ _ _ _ _ _ L (proj2 M) V D X Y))))).
Qed.
Definition failure env (s:nat->IFF) k :=
  exists r n z, 0<r<32 /\ StateNextCondition.winner (fst (s (S k))) r=None /\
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
 - intro X. destruct (proj1 (StateNextConflict.characterize _ _ _ _ L K R) X)
   as (r & n & z & B & W & NZ & Send & D & Risk & I & Y).
   exists r,n,z. exact (conj B (conj W (conj NZ (conj Send (conj D (conj
     (reduce _ _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) B NZ Risk) (conj I Y))))))).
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
   forall t, S (S (S t))=j -> DutTrace.signal (env (S (S t))) reset_n_id 1 1 ->
     DutTrace.signal (env (S t)) reset_n_id 1 1 ->
     flag (fst (s (S t))) 89879=false -> ~failure env s (S t)).
Proof.
 intro L. rewrite (StateNextAge.on_trace _ _ _ _ L).
 split;intros F R t E U V G D;subst j;apply (F R t eq_refl U V G).
 - exact (proj2 (characterize _ _ _ _ (DutEdge.previous _ _ _ _ L) ltac:(lia) U) D).
 - exact (proj1 (characterize _ _ _ _ (DutEdge.previous _ _ _ _ L) ltac:(lia) U) D).
Qed.
End StateNextReleaseConflict.
