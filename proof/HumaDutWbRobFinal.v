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
From Huma Require Import HumaDutWbRobOwned HumaDutRobDoneHistory HumaDutRobDoneRecovery.
From Huma Require Import HumaDutWbRobGeneration.
Module WbRobFinal.
Import WbRob WbRobEdge WbRobRetained WbRobOrigin WbRobPacket WbRobExclusive WbRobOwner WbRobLatest WbRobEnqueue WbRobResident WbRobOwned WbRobGeneration.
Theorem allocated_tag start env snapshots k i :
  DutTrace.legal start env snapshots (S k) ->
  Priority.event (env k) (env (S k)) (fst (snapshots k)) i ->
  RobHistory.redirects env snapshots k ->
  forall s, (s<=i)%nat ->
  let retire := fst (snapshots k) in let n := RobPhysical.index retire s in
  exists t m, origin env snapshots k n t m /\
    (forall u l, origin env snapshots k n u l -> t=u /\ m=l) /\
    Prf.preg retire s = rename snapshots t m /\
    (forall p, (S (S t)<=p<=k)%nat -> recorded_tag (fst (snapshots p)) n = rename snapshots t m).
Proof.
  intros L E D s S0 retire n.
  pose proof (DutEdge.previous _ _ _ _ L) as K.
  pose proof (RobHistory.event_source _ _ _ _ _ L E D s S0) as B.
  destruct (WbRobGeneration.source _ _ _ _ _ K B) as [t [m A]].
  pose proof (proj2 (WbRobGeneration.packet _ _ _ _ _ _ _ K A)) as All.
  destruct (RobPhysical.event _ _ _ _ _ L E) as (I & C & _).
  destruct (Frame.at_edge _ _ _ _ K) as [d H].
  exists t,m. split;[exact A|]. split.
  - intros u l F. exact (WbRobGeneration.unique _ _ _ _ _ _ _ _ _ K A F).
  - split;[rewrite (slot_tag d retire s H C ltac:(lia));apply All;pose proof (proj1 (held _ _ _ _ _ _ A));lia|exact All].
Qed.
Definition completed (snapshots:nat->IFF) t k m n y :=
  exists j w l r, (S (S t)<=j<k)%nat /\ In (w,(l,r)) mapping /\
    let st := fst (snapshots j) in
    sent st w = true /\ n = Z.to_nat (rob_idx st w) /\
    regtag st w = rename snapshots t m /\ regtag st w <> 0 /\
    exclusive snapshots j k (regtag st w) r /\ ArbInteger.result st r = y.
Theorem commit start env snapshots k i y :
  DutTrace.legal start env snapshots (S k) ->
  Priority.event (env k) (env (S k)) (fst (snapshots k)) i ->
  RobHistory.redirects env snapshots k ->
  let retire := fst (snapshots k) in let n := RobPhysical.index retire i in
  (forall t m, origin env snapshots k n t m -> completed snapshots t k m n y) ->
  Z.testbit (Done.pending retire i) 0 = false /\ Bus.source (fst (snapshots (S k))) i rd_data = y.
Proof.
  intros L E D retire n P.
  destruct (allocated_tag _ _ _ _ _ L E D i (Nat.le_refl _)) as (t & m & A & _).
  destruct (P t m A) as (j & w & l & r & J & M & Sent & Index & Tag & NZ & X & <-).
  destruct (held _ _ _ _ _ _ A) as (_ & _ & R & _).
  pose proof (proj2 A) as T. fold retire n in R,T. rewrite Index in R,T.
  exact (proj2 (WbRobOwned.commit _ _ _ _ _ _ _ _ _ _ _ L J E M Sent T R Index Tag NZ X)).
Qed.
End WbRobFinal.
