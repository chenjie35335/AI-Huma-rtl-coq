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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutWbRob HumaDutWbRobEdge HumaDutRobDoneIndex
 HumaDutRobDonePhysical HumaDutRobDonePort HumaDutRobDoneCursor HumaDutRobDoneBase HumaDutPriority
 HumaDutSqNextFields HumaDutSqNextEntries.
From Huma Require Import HumaDutWbRobRetained HumaDutWbRobTagTrace.
From Huma Require Import HumaDutWbRobHistory HumaDutArbWriter HumaDutArbHistory.
From Huma Require Import HumaDutWbRobCommit HumaDutWbRobValue.
From Huma Require Import HumaDutWbRobReply.
From Huma Require Import HumaDutWbRobExclusive.
From Huma Require Import HumaDutWbRobOrigin HumaDutWbRobPacket HumaDutWbRobAlloc
 HumaDutMatchDispatch HumaDutMatchMux HumaDutMatchPath HumaDutMatchRoutes.
From Huma Require Import HumaDutWbRobOwner.
From Huma Require Import HumaDutWbRobLatest.
Module WbRobSource.
Import WbRob WbRobEdge WbRobRetained WbRobOrigin WbRobPacket WbRobExclusive WbRobOwner WbRobLatest.
Definition selected (snapshots:nat->IFF) k n t u :=
  last snapshots k n t /\ choice (fst (snapshots (S t))) n = Some u.
Lemma unique snapshots k n t u t' u' :
  selected snapshots k n t u -> selected snapshots k n t' u' -> t=t' /\ u=u'.
Proof.
  intros [A E] [B F]. pose proof (WbRobLatest.unique _ _ _ _ _ A B) as D.
  subst t'. rewrite E in F. injection F. auto.
Qed.
Theorem on_trace start env snapshots j k i n :
  DutTrace.legal start env snapshots (S k) -> (j<k)%nat ->
  Priority.event (env k) (env (S k)) (fst (snapshots k)) i ->
  let retire := fst (snapshots k) in
  unallocated snapshots j k n -> RobPhysical.index retire i = n ->
  Prf.preg retire i <> 0 ->
  exists t u, selected snapshots k n t u /\ In u MatchDispatch.dispatch /\
    (S (S t)<=j)%nat /\ Prf.preg retire i = tag (fst (snapshots t)) u /\
    (forall p, (S (S t)<=p<=k)%nat -> recorded_tag (fst (snapshots p)) n = tag (fst (snapshots t)) u).
Proof.
  intros L J E retire U D NZ.
  pose proof (DutEdge.previous _ _ _ _ L) as K.
  destruct (RobPhysical.event _ _ _ _ _ L E) as (I & C & _).
  destruct (Frame.at_edge _ _ _ _ K) as [d H].
  pose proof (slot_tag d retire _ H C I) as Tag. rewrite D in Tag.
  rewrite Tag in NZ.
  assert (N:(n<128)%nat).
  { rewrite <- D. exact (proj1 (RobPort.coordinates _ _ C I)). }
  destruct (WbRobLatest.find _ _ _ _ _ K ltac:(lia) N NZ) as [t [T [A B]]].
  destruct (preserved _ _ _ _ _ _ K N T A B NZ) as [_ [u [Choice [Member Keep]]]].
  exists t,u. split;[exact (conj (conj T (conj A B)) Choice)|].
  split;[exact Member|]. split.
  - destruct (Nat.le_gt_cases (S (S t)) j);[assumption|].
    unfold allocated in A. rewrite (U (S t) ltac:(lia)) in A. discriminate.
  - split;[rewrite Tag;apply Keep;lia|exact Keep].
Qed.
(* The remaining producer invariant only compares the winner with the
   original rename packet. No equality with the ROB storage is assumed. *)
Definition aligned (snapshots:nat->IFF) k n a :=
  forall t u, selected snapshots k n t u -> a=tag (fst (snapshots t)) u.
Theorem commit start env snapshots j k i w l r :
  DutTrace.legal start env snapshots (S k) -> (j<k)%nat ->
  Priority.event (env k) (env (S k)) (fst (snapshots k)) i ->
  In (w,(l,r)) mapping ->
  let st := fst (snapshots j) in let n := Z.to_nat (rob_idx st w) in let retire := fst (snapshots k) in
  sent st w = true -> unallocated snapshots j k n -> RobPhysical.index retire i = n ->
  aligned snapshots k n (regtag st w) -> Prf.preg retire i <> 0 -> exclusive snapshots j k (regtag st w) r ->
  Prf.preg retire i = regtag st w /\ Z.testbit (Done.pending retire i) 0 = false /\
  source (fst (snapshots (S k))) i rd_data = ArbInteger.result st r.
Proof.
  intros L J E M st n retire Sent U D Match NZ Unique.
  destruct (on_trace _ _ _ _ _ _ _ L J E U D NZ) as (t & u & Sel & _ & T & _ & Keep).
  refine (WbRobPacket.on_trace _ _ _ _ _ _ _ _ _ L J E M Sent U D _ NZ Unique).
  exact (eq_trans (Match _ _ Sel) (eq_sym (Keep j ltac:(lia)))).
Qed.
End WbRobSource.
