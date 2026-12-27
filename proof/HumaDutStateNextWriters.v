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
Module StateNextWriters.
Import WbRobRetained StateNextOwner StateNextInput StateNextFree StateNextClaim StateNextWindow.
Definition cause env (s:nat->IFF) p q i h a :=
 let x:=fst (s p) in let y:=fst (s q) in
 (p=q -> i<>h) /\
 (StateNextReuse.bypassed x a i \/ StateNextReuse.bypassed y a h \/
  exists r l, grant x i a r /\ grant y h a l /\
  let u:=address x r in let v:=address y l in
  ((u=v /\ p<>q /\ exists k m,StateNextPoolHistory.last env s u a p k /\
                         StateNextPoolHistory.last env s v a q m) \/
   (u<>v /\ StateNextPoolHistory.pair env s u v a p q))).
Lemma classify start env s k m n n' a t i p u h q :
 DutTrace.legal start env s k -> (m<=k)%nat -> a<>0 ->
 ((m<S (S t))%nat \/ n<>n') ->
 trace env s k n a t i p -> trace env s m n' a u h q -> cause env s p q i h a.
Proof.
 intros L M NZ D X Y.
 assert (N:p=q -> i<>h).
 { intro E. destruct (StateNextReuse.classify _ _ _ _ _ _ _ _ _ _ _ _ _ _ L M D X Y) as [W|[V _]];congruence. }
 split;[exact N|].
 destruct (StateNextReuse.route _ _ _ _ _ _ _ _ _ L X) as [I F].
 destruct (StateNextReuse.route _ _ _ _ _ _ _ _ _ (prefix _ _ _ _ m L M) Y) as [J G].
 unfold allocated in F,G.
 destruct (elim (fst (s p)) i) eqn:A;[left;exact (conj A F)|right].
 destruct (elim (fst (s q)) h) eqn:B;[left;exact (conj B G)|right].
 destruct F as [r R]. destruct G as [l T]. exists r,l. split;[exact R|]. split;[exact T|].
 destruct X as [Age [_ [_ [[P _] _]]]]. destruct Y as [Age' [_ [_ [[Q _] _]]]].
 pose proof (prefix _ _ _ _ p L ltac:(lia)) as LP.
 pose proof (prefix _ _ _ _ q L ltac:(lia)) as LQ.
 pose (x:=fst (s p)). pose (y:=fst (s q)).
 assert (U:0<=address x r<128) by (apply Z.mod_pos_bound;lia).
 assert (V:0<=address y l<128) by (apply Z.mod_pos_bound;lia).
 pose proof (eq_sym (proj2 (proj2 (proj2 (proj2 R))))) as RT.
 pose proof (eq_sym (proj2 (proj2 (proj2 (proj2 T))))) as TT.
 destruct (Z.eq_dec (address x r) (address y l)) as [W|W].
 - left. split;[exact W|]. split.
   + intro E. specialize (N E). unfold x,y in W. subst q.
     destruct (Frame.at_edge _ _ _ _ LP) as [d H].
     exact (proj1 (StateNextExclusive.duplicate _ _ H i h a r l I J N R T) W).
   + destruct (StateNextPoolHistory.latest _ _ _ _ _ _ LP (proj1 P) U RT) as [b C].
     destruct (StateNextPoolHistory.latest _ _ _ _ _ _ LQ (proj1 Q) V TT) as [c Z].
     exists b,c. exact (conj C Z).
 - right. split;[exact W|]. exact (proj1 (StateNextPoolHistory.collision _ _ _ _ _ _ _ _ LP LQ
     (proj1 P) (proj1 Q) U V W NZ) (conj RT TT)).
Qed.
Definition clash env (s:nat->IFF) r a k n :=
  recorded_tag (fst (s k)) n <> a \/
  exists t i p, trace env s k n a t i p /\
    (RobIndex.phy_pending (fst (s k)) n = 0 \/
     StateNextRat.rename (fst (s p)) r = a \/
     exists m n' t' i' p', (p<m<=k)%nat /\
       ((m<S (S t))%nat \/ n<>n') /\
       retired s m r a n' /\ trace env s m n' a t' i' p' /\ cause env s p p' i i' a).
Lemma exact_clash start env s k r a n : a<>0 -> DutTrace.legal start env s k ->
 StateNextConflict.clash env s r a k n <-> clash env s r a k n.
Proof.
 intros NZ L. split;intros [D|(t & i & p & X & R)];try now left.
 all:right;exists t,i,p;split;[exact X|];destruct R as [R|[R|R]];[now left|now right;left|right;right].
 - destruct R as (m & q & u & h & v & B & D & W & Y).
   exists m,q,u,h,v. exact (conj B (conj D (conj W (conj Y (classify _ _ _ _ _ _ _ _ _ _ _ _ _ _ L (proj2 B) NZ D X Y))))).
 - destruct R as (m & q & u & h & v & B & D & W & Y & _).
   exists m,q,u,h,v. exact (conj B (conj D (conj W Y))).
Qed.
Definition failure env (s:nat->IFF) k :=
  exists r n z, 0<r<32 /\ StateNextCondition.winner (fst (s (S k))) r=None /\
    let st:=fst (s k) in let a:=StateNextRat.rename st r in
    let old:=ArbReplay.replay s a k in let xs:=ArbResults.results st a in
    a<>0 /\ StateNextProducer.issued st n a z /\ z<>old /\
    clash env s r a k n /\ In z xs /\ old<>fold_right Z.lor 0 xs.
Lemma precise start env s k : DutTrace.legal start env s k ->
 StateNextConflict.failure env s k <-> failure env s k.
Proof.
 intro L. split;intros (r & n & z & R & W & NZ & A & D & X & Y);exists r,n,z;
  refine (conj R (conj W (conj NZ (conj A (conj D (conj _ Y)))))).
 - exact (proj1 (exact_clash _ _ _ _ _ _ _ NZ L) X).
 - exact (proj2 (exact_clash _ _ _ _ _ _ _ NZ L) X).
Qed.
Theorem on_trace start env s j :
  DutTrace.legal start env s j ->
  DutTrace.guarded (fst (s j)) (nth 112 assert_ports (0,0)) <->
  (DutTrace.signal (env j) reset_n_id 1 1 ->
    forall t, S (S (S t)) = j -> DutTrace.signal (env (S (S t))) reset_n_id 1 1 ->
      DutTrace.signal (env (S t)) reset_n_id 1 1 ->
      flag (fst (s (S t))) 89879 = false -> ~ failure env s (S t)).
Proof.
 intro L. rewrite (StateNextConflict.on_trace _ _ _ _ L).
 split;intros F R t E U V G D;apply (F R t E U V G).
 - exact (proj2 (precise _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) D).
 - exact (proj1 (precise _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) D).
Qed.
End StateNextWriters.
