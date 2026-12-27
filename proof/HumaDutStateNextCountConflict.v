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
From Huma Require Import HumaDutStateNextReusedTag HumaDutStateNextReleaseConflict HumaDutStateNextPushEvent
 HumaDutStateNextPushIndex HumaDutStateNextPushPayload HumaDutPrf HumaDutReclaim.
Module StateNextCountConflict.
Import StateNextRetiredTag StateNextPoolHistory WbRobRetained StateNextOwner StateNextInput StateNextFree StateNextClaim StateNextWindow.
Definition between st i h v :=
 exists j,(i<j<=h)%nat /\ Reclaim.enabled st j=true /\ Prf.preg st j=v.
Definition returns env s p a v k i:=last env s a v p k /\ physical env s k a v i.
Definition seeded env s p a v:=exists k,last env s a v p k /\ seed env a v k.
Definition duplicate env (s:nat->IFF) p q a b v:=
 (seeded env s p a v /\ released_from env s q b v) \/
 (released_from env s p a v /\ seeded env s q b v) \/
 exists k l i h, returns env s p a v k i /\ returns env s q b v l h /\
 (k=l -> between (fst (s k)) i h v \/ between (fst (s k)) h i v).
Lemma both start env s p q a b v :
 DutTrace.legal start env s p -> v<>0 -> a<>b -> StateNextRetiredTag.origin env s p a v -> StateNextRetiredTag.origin env s q b v ->
 duplicate env s p q a b v.
Proof.
 intros L V D [A|A] [B|B].
 - destruct A as [k [_ [_ X]]],B as [l [_ [_ Y]]].
   destruct (a<?95),(b<?95);lia.
 - left. now split.
 - right;left;now split.
 - right;right. destruct A as (k & i & X & P),B as (l & h & Y & Q).
   exists k,l,i,h. split;[now split|]. split;[now split|]. intro E. subst l.
   pose proof (prefix _ _ _ _ k L (Nat.lt_le_incl _ _ (proj1 X))) as T.
   destruct P as [_ [[I [G [M W]]] _]],Q as [_ [[J [F [N Z]]] _]].
   destruct (Nat.lt_trichotomy i h) as [A|[A|A]].
   + left. exact (StateNextReusedTag.repeated _ _ _ _ _ _ _ T (conj A J) G W F Z).
   + subst h;congruence.
   + right. exact (StateNextReusedTag.repeated _ _ _ _ _ _ _ T (conj A I) F Z G W).
Qed.
Definition pair env (s:nat->IFF) p q i h v :=
 let x:=fst (s p) in let y:=fst (s q) in
 (p=q -> i<>h) /\
 (StateNextReuse.bypassed x v i \/ StateNextReuse.bypassed y v h \/
  exists r l, grant x i v r /\ grant y h v l /\
  let a:=address x r in let b:=address y l in
   ((a=b /\ p<>q /\ StateNextRetiredTag.origin env s p a v /\ StateNextRetiredTag.origin env s q b v) \/
   (a<>b /\ duplicate env s p q a b v))).
Lemma sharpen start env s k m n n' v t i p u h q :
 DutTrace.legal start env s k -> (m<=k)%nat -> v<>0 ->
 trace env s k n v t i p -> trace env s m n' v u h q ->
 StateNextReleaseConflict.pair env s p q i h v -> pair env s p q i h v.
Proof.
 intros L M V X Y [D C]. split;[exact D|].
 destruct C as [C|[C|(r & l & F & G & Z)]];[now left|now right;left|].
 right;right. exists r,l. split;[exact F|]. split;[exact G|].
 destruct Z as [Z|[Z _]];[now left|]. right. split;[exact Z|].
 destruct X as [T [_ [_ [[P [R _]] _]]]]. destruct Y as [U [_ [_ [[Q [S0 _]] _]]]].
 pose proof (prefix _ _ _ _ p L ltac:(lia)) as LP.
 pose proof (prefix _ _ _ _ q L ltac:(lia)) as LQ.
 assert (A:0<=address (fst (s p)) r<128) by (apply Z.mod_pos_bound;lia).
 assert (B:0<=address (fst (s q)) l<128) by (apply Z.mod_pos_bound;lia).
 destruct (StateNextPoolHistory.latest _ _ _ _ _ _ LP (proj1 P) A (eq_sym (proj2 (proj2 (proj2 (proj2 F)))))) as [a E].
 destruct (StateNextPoolHistory.latest _ _ _ _ _ _ LQ (proj1 Q) B (eq_sym (proj2 (proj2 (proj2 (proj2 G)))))) as [b H].
 exact (both _ _ _ _ _ _ _ _ LP V Z (release_or_reset _ _ _ _ _ _ _ LP R A E)
  (release_or_reset _ _ _ _ _ _ _ LQ S0 B H)).
Qed.
Definition clash env (s:nat->IFF) r a k n :=
 recorded_tag (fst (s k)) n <> a \/
 exists t i p, trace env s k n a t i p /\
  (RobIndex.phy_pending (fst (s k)) n=0 \/ StateNextReleaseConflict.reset_tag env s r p i a \/
   exists m n' t' i' q, (m<=k)%nat /\ ((m<S (S t))%nat \/ n<>n') /\
   retired s m r a n' /\ trace env s m n' a t' i' q /\ pair env s p q i i' a).
Lemma reduce start env s k r a n:
 DutTrace.legal start env s k -> 0<r<32 -> a<>0 ->
 StateNextConflict.clash env s r a k n -> clash env s r a k n.
Proof.
 intros L B V C. destruct (StateNextReleaseConflict.reduce _ _ _ _ _ _ _ L B V C) as [A|(t & i & p & X & D)]; [now left|].
 right. exists t,i,p. split;[exact X|].
 destruct D as [D|[D|(m & z & u & h & q & M & N & W & Y & P)]];[now left|now right;left|].
 right;right. exists m,z,u,h,q. exact (conj M (conj N (conj W (conj Y
  (sharpen _ _ _ _ _ _ _ _ _ _ _ _ _ _ L M V X Y P))))).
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
End StateNextCountConflict.
