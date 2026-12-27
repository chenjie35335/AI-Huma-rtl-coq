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
Module WbRobPacket.
Import WbRob WbRobEdge WbRobRetained WbRobCommit WbRobReply WbRobExclusive.
Definition allowed st w :=
  flag st PhysicalGuard.running && negb (flag st 89879) &&
  negb (flag st 236994 && negb (Z.land (pick st 32 (slot w 113)) (word st 165934) =? 0)).
Definition writes st w := (pick st 1 (slot w 145) =? 1).
Definition sent st w := allowed st w && enabled st w && writes st w.
Lemma route d st w l r a :
  observed d st -> In (w,(l,r)) mapping ->
  ArbResults.hit st a l r = (sent st w && (regtag st w =? a)).
Proof.
  intros H M. destruct (wiring _ _ _ M) as
    (_ & _ & V & U & C & D & E & Dep & Reg & _ & _ & [K _] & _).
  pose proof (tap_bit d st H _ _ _ V) as X.
  assert (G : PhysicalGuard.read d st (id (unblocked w)) true).
  { apply (compute d st H _ _ _ _ _ _ U). reflexivity. }
  destruct K as [_ [T _]]. rewrite E in T.
  destruct (good_tap d st H 1 _ ltac:(lia) T) as [Z B].
  destruct (bool1 _ Z) as [b Bv]. rewrite Bv in B.
  pose proof (logical d st H _ _ _ _ b D X B) as R.
  unfold ArbResults.hit,ArbKill.keep,sent,allowed,enabled,writes,regtag.
  rewrite E,Dep,Reg,(ReadRoute.bit_value _ _ _ _ R),
    (ReadRoute.bit_value _ _ _ _ (gate_and _ _ H _ _ _ _ _ _ _ C X G)),Bv.
  destruct b,(flag st PhysicalGuard.running),(flag st 89879),(flag st (id (live w))),
    (negb (flag st 236994 && negb (Z.land (pick st 32 (slot w 113)) (word st 165934) =? 0)));reflexivity.
Qed.
Corollary on_trace start env snapshots j k i w l r :
  DutTrace.legal start env snapshots (S k) -> (j<k)%nat ->
  Priority.event (env k) (env (S k)) (fst (snapshots k)) i ->
  In (w,(l,r)) mapping ->
  let st := fst (snapshots j) in let n := Z.to_nat (rob_idx st w) in let retire := fst (snapshots k) in
  sent st w = true -> unallocated snapshots j k n -> RobPhysical.index retire i = n ->
  regtag st w = recorded_tag st n -> Prf.preg retire i <> 0 -> exclusive snapshots j k (regtag st w) r ->
  Prf.preg retire i = regtag st w /\ Z.testbit (Done.pending retire i) 0 = false /\
  source (fst (snapshots (S k))) i rd_data = ArbInteger.result st r.
Proof.
  intros L J E M st n retire Sent U D Match NZ Unique.
  destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ j L ltac:(lia))) as [d H].
  refine (WbRobExclusive.on_trace _ _ _ _ _ _ _ _ _ _ L J E M _ U D Match NZ Unique).
  fold st. rewrite (route d st _ _ _ _ H M),Sent,Z.eqb_refl. reflexivity.
Qed.
End WbRobPacket.
