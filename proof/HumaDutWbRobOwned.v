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
From Huma Require Import HumaDutWbRobLatest HumaDutWbRobSource HumaDutWbRobIngress HumaDutRobDoneBank
 HumaDutRobDoneEnqueue HumaDutRobDoneAllocation HumaDutRobDoneDispatch HumaDutRobDoneRetention.
From Huma Require Import HumaDutWbRobEnqueue HumaDutRobDoneProgress HumaDutRobDoneCapacity
 HumaDutRobDoneOccupancy.
From Huma Require Import HumaDutWbRobResident.
Module WbRobOwned.
Import WbRob WbRobEdge WbRobRetained WbRobOrigin WbRobPacket WbRobExclusive WbRobOwner WbRobLatest WbRobEnqueue WbRobResident.
Definition issued (snapshots:nat->IFF) t n m := targets (fst (snapshots (S t))) n m.
Definition rename (snapshots:nat->IFF) t m := tag (fst (snapshots t)) (WbRobEnqueue.lane m).
Lemma path start env snapshots t k n m :
  DutTrace.legal start env snapshots k -> (S (S t)<=k)%nat -> (n<128)%nat ->
  issued snapshots t n m -> resident snapshots t k n -> live (fst (snapshots k)) n ->
  forall p, (S (S t)<=p<=k)%nat -> recorded_tag (fst (snapshots p)) n = rename snapshots t m.
Proof.
  intros L T N A R K.
  pose proof (retained _ _ _ _ _ _ L N R) as U.
  assert (Run:forall p, (S t<=p<k)%nat -> flag (fst (snapshots p)) PhysicalGuard.running = true).
  { intros p P. apply (reset_free _ _ _ _ n (prefix _ _ _ _ (S p) L ltac:(lia))).
    destruct (Nat.eq_dec (S p) k) as [->|D];[exact K|apply R;lia]. }
  assert (Init:recorded_tag (fst (snapshots (S (S t)))) n = rename snapshots t m).
  { destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [d H].
    destruct (WbRobEnqueue.selected _ _ _ _ H N A) as [B E].
    rewrite (at_alloc _ _ _ _ _ (prefix _ _ _ _ _ L T) N B),(Run (S t) ltac:(lia)),E. reflexivity. }
  intros p. induction p as [|p IH];intro P;[lia|].
  destruct (Nat.eq_dec (S p) (S (S t))) as [->|D]; [exact Init|].
  rewrite (WbRobTag.capture _ _ _ _ _ (prefix _ _ _ _ (S p) L ltac:(lia)) N (U p ltac:(lia))).
  rewrite (Run p ltac:(lia)). apply IH. lia.
Qed.
Theorem commit start env snapshots t j k m i w l r :
  DutTrace.legal start env snapshots (S k) -> (S (S t)<=j<k)%nat ->
  Priority.event (env k) (env (S k)) (fst (snapshots k)) i ->
  In (w,(l,r)) mapping ->
  let st := fst (snapshots j) in let n := Z.to_nat (rob_idx st w) in let retire := fst (snapshots k) in
  sent st w = true -> issued snapshots t n m -> resident snapshots t k n ->
  RobPhysical.index retire i = n -> regtag st w = rename snapshots t m ->
  regtag st w <> 0 -> exclusive snapshots j k (regtag st w) r ->
  Prf.preg retire i = regtag st w /\ Z.testbit (Done.pending retire i) 0 = false /\
  source (fst (snapshots (S k))) i rd_data = ArbInteger.result st r.
Proof.
  intros L J E M st n retire Sent A R D Match NZ Unique.
  pose proof (DutEdge.previous _ _ _ _ L) as K.
  destruct (RobPhysical.event _ _ _ _ _ L E) as (I & C & _).
  destruct (Frame.at_edge _ _ _ _ K) as [d H].
  assert (N:(n<128)%nat).
  { rewrite <- D. exact (proj1 (RobPort.coordinates _ _ C I)). }
  assert (V:live retire n) by (rewrite <- D;exact (committed _ _ _ _ _ L E)).
  pose proof (path _ _ _ t _ _ _ K ltac:(lia) N A R V) as Hist.
  refine (WbRobPacket.on_trace _ _ _ _ _ _ _ _ _ L (proj2 J) E M Sent _ D _ _ Unique).
  - intros p P. apply (retained _ _ _ _ _ _ K N R). lia.
  - exact (eq_trans Match (eq_sym (Hist j ltac:(lia)))).
  - fold retire. rewrite (slot_tag d retire i H C I). rewrite D.
    unfold retire. rewrite (Hist k ltac:(lia)), <- Match. exact NZ.
Qed.
End WbRobOwned.
