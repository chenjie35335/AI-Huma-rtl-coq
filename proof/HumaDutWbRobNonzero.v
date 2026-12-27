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
From Huma Require Import HumaDutWbRobFinal.
Module WbRobNonzero.
Import WbRob WbRobEdge WbRobRetained WbRobOrigin WbRobPacket WbRobExclusive WbRobOwner WbRobLatest WbRobEnqueue WbRobResident WbRobOwned.
Definition allocated_lane snapshots k n t m :=
  WbRobLatest.last snapshots k n t /\ issued snapshots t n m.
Lemma unique start env snapshots k n t m u l :
  DutTrace.legal start env snapshots k ->
  allocated_lane snapshots k n t m -> allocated_lane snapshots k n u l -> t=u /\ m=l.
Proof.
  intros L [A X] [B Y]. pose proof (WbRobLatest.unique _ _ _ _ _ A B) as D. subst u.
  destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(pose proof (proj1 A);lia))) as [d H].
  split;[reflexivity|exact (WbRobEnqueue.same _ _ _ _ _ H X Y)].
Qed.
Theorem allocated_tag start env snapshots k i :
  DutTrace.legal start env snapshots (S k) ->
  Priority.event (env k) (env (S k)) (fst (snapshots k)) i ->
  let retire := fst (snapshots k) in let n := RobPhysical.index retire i in
  Prf.preg retire i <> 0 ->
  exists t m, allocated_lane snapshots k n t m /\
    (forall u l, allocated_lane snapshots k n u l -> t=u /\ m=l) /\
    Prf.preg retire i = rename snapshots t m /\
    (forall p, (S (S t)<=p<=k)%nat -> recorded_tag (fst (snapshots p)) n = rename snapshots t m).
Proof.
  intros L E retire n NZ.
  pose proof (DutEdge.previous _ _ _ _ L) as K.
  destruct (RobPhysical.event _ _ _ _ _ L E) as (I & C & _).
  destruct (Frame.at_edge _ _ _ _ K) as [d H].
  pose proof (slot_tag d retire _ H C I) as Tag. fold n in Tag.
  rewrite Tag in NZ.
  assert (Pos:(0<k)%nat).
  { destruct k;[|lia]. destruct E as [_ [R _]].
    destruct K as (x & ins & outs & rows & _ & _ & _ & _ & _ & Z & _).
    discriminate (Retire.unique _ _ _ _ _ R Z). }
  pose proof (proj1 (RobPort.coordinates _ _ C I)) as N.
  change (n<128)%nat in N.
  destruct (WbRobLatest.find _ _ _ _ _ K Pos N NZ) as [t [T [A U]]].
  destruct (preserved _ _ _ _ _ _ K N T A U NZ) as [_ [r [Choice [_ Keep]]]].
  destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) K ltac:(lia))) as [e G].
  destruct (proj1 (WbRobEnqueue.allocation e _ _ _ G N) (conj A Choice)) as [m [B ->]].
  assert (Src:allocated_lane snapshots k n t m) by exact (conj (conj T (conj A U)) B).
  exists t,m. split;[exact Src|]. split.
  - intros u l F. exact (unique _ _ _ _ _ _ _ _ _ K Src F).
  - split;[rewrite Tag;apply Keep;lia|exact Keep].
Qed.
(* No assumption about the recovery window. The actual nonzero destination
   tag implies that the entry was populated after the initial reset. *)
Theorem commit start env snapshots k i y :
  DutTrace.legal start env snapshots (S k) ->
  Priority.event (env k) (env (S k)) (fst (snapshots k)) i ->
  let retire := fst (snapshots k) in let n := RobPhysical.index retire i in
  Prf.preg retire i <> 0 ->
  (forall t m, allocated_lane snapshots k n t m -> WbRobFinal.completed snapshots t k m n y) ->
  Z.testbit (Done.pending retire i) 0 = false /\ Bus.source (fst (snapshots (S k))) i rd_data = y.
Proof.
  intros L E retire n NZ P.
  destruct (allocated_tag _ _ _ _ _ L E NZ) as (t & m & A & _ & _ & Labels).
  destruct (P t m A) as (j & w & l & r & J & M & Sent & Index & Tag & _ & X & <-).
  destruct (proj1 A) as [_ [_ U]].
  fold retire n in U. rewrite Index in U.
  refine (proj2 (WbRobPacket.on_trace _ _ _ _ _ _ _ _ _ L (proj2 J) E M Sent _ Index _ NZ X)).
  - intros p Q. apply U. lia.
  - rewrite <- Index. exact (eq_trans Tag (eq_sym (Labels j ltac:(lia)))).
Qed.
Definition result (snapshots:nat->IFF) k i y :=
  let retire := fst (snapshots k) in let n := RobPhysical.index retire i in
  if Prf.preg retire i =? 0 then 0=y
  else forall t m, allocated_lane snapshots k n t m -> WbRobFinal.completed snapshots t k m n y.
Theorem value start env snapshots k i y :
  DutTrace.legal start env snapshots (S k) ->
  Priority.event (env k) (env (S k)) (fst (snapshots k)) i ->
  result snapshots k i y -> Bus.source (fst (snapshots (S k))) i rd_data = y.
Proof.
  intros L E. unfold result. cbv zeta.
  destruct (Prf.preg (fst (snapshots k)) i =? 0) eqn:B; intro R.
  - rewrite (Prf.on_trace _ _ _ _ _ L (proj1 (proj2 E)) (proj1 (RobPhysical.event _ _ _ _ _ L E))).
    apply (proj1 (PrfWriter.exact_value _ _ _ _ _ _ L)).
    unfold PrfWriter.produces. rewrite B. exact R.
  - exact (proj2 (commit _ _ _ _ _ _ L E (proj1 (Z.eqb_neq _ _) B) R)).
Qed.
End WbRobNonzero.
