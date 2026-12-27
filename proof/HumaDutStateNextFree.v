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
Module StateNextFree.
Import WbRobRetained StateNextOwner StateNextGrant StateNextInput StateNextDepth StateNextWindow.
(* Physical head-relative position, including wrap. The two limits are
   independent: a port must exist and its rank must still be in the pool. *)
Definition grant st i a h :=
  (h<8)%nat /\ Z.of_nat h < depth st < 128 /\
  took st h i=true /\ flag st (id (available (line h)))=true /\
  a=StateNextArray.data st (address st h).
Definition allocated st i a :=
  if elim st i then a=bypass st i else exists h, grant st i a h.
Definition path env (s:nat->IFF) k n a p :=
  exists t i, (S (S t)<=k)%nat /\ unallocated s (S (S t)) k n /\
  WbRobEnqueue.targets (fst (s (S t))) n i /\
  StateNextSource.selected env s i t p /\ allocated (fst (s p)) i a.
Lemma from_trace start env s k n a t i p :
  DutTrace.legal start env s k -> StateNextClaim.trace env s k n a t i p ->
  path env s k n a p.
Proof.
  intros L [T [Q [V [P R]]]].
  exists t,i. refine (conj T (conj Q (conj V (conj P _)))).
  destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ p L ltac:(pose proof (proj1 P);lia))) as [d H].
  unfold allocated. destruct R as [[E B]|[E (h & K & S & A & B)]];rewrite E;[exact B|].
  exists h. exact (conj K (conj (in_range _ _ H _ K A) (conj S (conj A
      (eq_trans B (StateNextWindow.selected _ _ H _ K)))))).
Qed.
Definition in_use env (s:nat->IFF) k r a n p :=
  StateNextRat.rename (fst (s p)) r = a \/
  exists m n' p', (p<m<=k)%nat /\ retired s m r a n' /\
                  path env s m n' a p' /\
                  (n<>n' \/ exists t i, (m<S (S t)<=k)%nat /\
                    StateNextSource.selected env s i t p /\
                    WbRobEnqueue.targets (fst (s (S t))) n i).
Definition hazard env (s:nat->IFF) k r n a :=
  recorded_tag (fst (s k)) n<>a \/
  exists p, path env s k n a p /\
    (RobIndex.phy_pending (fst (s k)) n=0 \/ in_use env s k r a n p).
Lemma reduce start env s k r n a :
  DutTrace.legal start env s k -> StateNextConflict.clash env s r a k n ->
  hazard env s k r n a.
Proof.
  intros L [Bad|(t & i & p & T & D)];[now left|].
  right. exists p. split;[exact (from_trace _ _ _ _ _ _ _ _ _ L T)|].
  destruct D as [D|[A|(m & q & u & b & p' & B & Y & R & X)]];[now left|right;now left|].
  right;right. exists m,q,p'. split;[exact B|]. split;[exact R|]. split.
  - exact (from_trace _ _ _ _ _ _ _ _ _ (prefix _ _ _ _ m L (proj2 B)) X).
  - destruct Y as [M|N];[right|now left]. exists t,i.
    destruct T as (K & _ & A & P & _). exact (conj (conj M K) (conj P A)).
Qed.
Definition clear env (s:nat->IFF) k :=
  forall r n a z, 0<r<32 -> a<>0 -> StateNextRat.rename (fst (s k)) r = a ->
    StateNextProducer.issued (fst (s k)) n a z ->
    hazard env s k r n a -> z=ArbReplay.replay s a k.
Theorem on_trace start env s j :
  DutTrace.legal start env s j ->
  (forall t, S (S (S t)) = j ->
    DutTrace.signal (env j) reset_n_id 1 1 ->
    DutTrace.signal (env (S (S t))) reset_n_id 1 1 ->
    DutTrace.signal (env (S t)) reset_n_id 1 1 ->
    flag (fst (s (S t))) 89879 = false -> clear env s (S t)) ->
  DutTrace.guarded (fst (s j)) (nth 112 assert_ports (0,0)).
Proof.
  intros L G. apply (proj2 (StateNextConflict.on_trace _ _ _ _ L)).
  intros R t E U V F (r & n & z & B & _ & NZ & Send & D & Risk & _).
  apply D. apply (G t E R U V F r n _ z B NZ eq_refl Send).
  exact (reduce _ _ _ _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia)) Risk).
Qed.
End StateNextFree.
