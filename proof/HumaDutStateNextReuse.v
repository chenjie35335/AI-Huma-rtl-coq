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
Module StateNextReuse.
Import WbRobRetained StateNextOwner StateNextInput StateNextFree StateNextClaim StateNextWindow.
Definition distinct (st:State) :=
 forall k l, (k<8)%nat -> (l<8)%nat ->
 Z.of_nat k < StateNextDepth.depth st -> Z.of_nat l < StateNextDepth.depth st ->
 address st k <> address st l ->
 StateNextArray.data st (address st k) <> StateNextArray.data st (address st l).
Definition duplicated st a :=
 exists k l,(k<8)%nat /\ (l<8)%nat /\
 Z.of_nat k < StateNextDepth.depth st /\ Z.of_nat l < StateNextDepth.depth st /\
 address st k <> address st l /\
 a=StateNextArray.data st (address st k) /\ a=StateNextArray.data st (address st l).
Lemma pool st a : distinct st -> ~duplicated st a.
Proof. intros D (k & l & K & L & X & Y & A & B & C). apply (D _ _ K L X Y A). congruence. Qed.
Definition bypassed st a i := elim st i=true /\ a=bypass st i.
Definition cause (s:nat->IFF) p q i h a :=
 p<>q \/ (i<>h /\ (bypassed (fst (s p)) a i \/ bypassed (fst (s p)) a h \/ duplicated (fst (s p)) a)).
Lemma route start env s k n a t i p :
 DutTrace.legal start env s k -> trace env s k n a t i p ->
 (i<8)%nat /\ allocated (fst (s p)) i a.
Proof.
 intros L [T [_ [[[I _] _] [P R]]]]. split;[exact I|].
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ p L ltac:(pose proof (proj1 P);lia))) as [d H].
 unfold allocated. destruct R as [[E B]|[E (h & K & S & A & B)]];rewrite E;[exact B|].
 exists h. exact (conj K (conj (StateNextDepth.in_range _ _ H _ K A) (conj S (conj A
      (eq_trans B (StateNextWindow.selected _ _ H _ K)))))).
Qed.
Theorem classify start env s k m n n' a t i p u h q :
 DutTrace.legal start env s k -> (m<=k)%nat ->
 ((m<S (S t))%nat \/ n<>n') ->
 trace env s k n a t i p -> trace env s m n' a u h q -> cause s p q i h a.
Proof.
 intros L M D X Y. destruct (Nat.eq_dec p q) as [<-|N];[right|now left].
 assert (N:i<>h).
 { intro W. subst h. destruct (StateNextUnique.unique _ _ _ _ _ _ _ _ _ _ _ _ _ L M X Y) as [-> ->].
   destruct D as [D|D];[pose proof (proj1 Y);lia|contradiction]. }
 split;[exact N|].
 destruct (route _ _ _ _ _ _ _ _ _ L X) as [I F].
 pose proof (prefix _ _ _ _ m L M) as P.
 destruct (route _ _ _ _ _ _ _ _ _ P Y) as [J G].
 unfold allocated in F,G.
 destruct (elim (fst (s p)) i) eqn:A;[left;exact (conj A F)|right].
 destruct (elim (fst (s p)) h) eqn:B;[left;exact (conj B G)|right].
 destruct F as [r R]. destruct G as [l T].
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ p L
   ltac:(destruct X as [Z [_ [_ [[W _] _]]]];lia))) as [d H].
 pose proof (proj1 (StateNextExclusive.duplicate _ _ H i h a r l I J N R T)) as E.
 destruct R as [U [[V _] [_ [_ C]]]]. destruct T as [S0 [[V0 _] [_ [_ C0]]]].
 exists r,l. exact (conj U (conj S0 (conj V (conj V0 (conj E (conj C C0)))))).
Qed.
(* A conflict between two claim traces needs a distinguishable source.
   Rename stalls retain the old source, so they do not count as a fresh grant. *)
Definition clash env (s:nat->IFF) r a k n :=
  recorded_tag (fst (s k)) n <> a \/
  exists t i p, trace env s k n a t i p /\
    (RobIndex.phy_pending (fst (s k)) n = 0 \/
     StateNextRat.rename (fst (s p)) r = a \/
     exists m n' t' i' p', (p<m<=k)%nat /\
       ((m<S (S t))%nat \/ n<>n') /\
       retired s m r a n' /\ trace env s m n' a t' i' p' /\ cause s p p' i i' a).
Lemma exact_clash start env s k r a n : DutTrace.legal start env s k ->
 StateNextConflict.clash env s r a k n <-> clash env s r a k n.
Proof.
 intro L. split;intros [D|(t & i & p & X & R)];try now left.
 all:right;exists t,i,p;split;[exact X|];destruct R as [R|[R|R]];[now left|now right;left|right;right].
 - destruct R as (m & q & u & h & v & B & D & W & Y).
   exists m,q,u,h,v. exact (conj B (conj D (conj W (conj Y (classify _ _ _ _ _ _ _ _ _ _ _ _ _ _ L (proj2 B) D X Y))))).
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
 - exact (proj1 (exact_clash _ _ _ _ _ _ _ L) X).
 - exact (proj2 (exact_clash _ _ _ _ _ _ _ L) X).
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
End StateNextReuse.
