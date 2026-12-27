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
From Huma Require Import HumaDutWbRobCommit.
Module WbRobValue.
Import WbRob WbRobEdge WbRobRetained WbRobCommit.
Theorem on_trace start env snapshots j k i w l r a :
  DutTrace.legal start env snapshots (S k) -> (j<k)%nat ->
  Priority.event (env k) (env (S k)) (fst (snapshots k)) i ->
  In (w,(l,r)) mapping ->
  let st := fst (snapshots j) in let after := fst (snapshots (S j)) in
  let n := Z.to_nat (rob_idx st w) in let retire := fst (snapshots k) in
  let y := ArbInteger.result st r in
  Arb.hit after a (fst l) = true ->
  unallocated snapshots j k n -> RobPhysical.index retire i = n ->
  regtag st w = recorded_tag st n -> Prf.preg retire i <> 0 ->
  compatible after a y -> remains snapshots (S j) k a y ->
  Prf.preg retire i = a /\ Z.testbit (Done.pending retire i) 0 = false /\
  source (fst (snapshots (S k))) i rd_data = y.
Proof.
  intros L J E M st after n retire y Hit U D Match NZ C P.
  pose proof (DutEdge.previous _ _ _ _ L) as K.
  destruct (WbRobRetained.on_trace _ _ _ _ _ _ _ _ _ _ L J E M Hit U D)
    as (T & V & A & B & Tag).
  fold st after n retire y in T,V,A,B,Tag.
  rewrite Tag in NZ.
  pose proof (proj1 (RobPhysical.event _ _ _ _ _ L E)) as I.
  assert (N:(n<128)%nat).
  { rewrite <- D. exact (proj1 (RobPort.coordinates _ _ (proj1 (proj2 (RobPhysical.event _ _ _ _ _ L E))) I)). }
  destruct (WbRobHistory.tags _ _ _ j k n K ltac:(lia) N U NZ) as [Tags Active].
  assert (Q : Prf.preg retire i = a).
  { rewrite Tag, <- T, Match. symmetry. apply Tags;lia. }
  assert (R : flag after PhysicalGuard.running = true).
  { destruct (Nat.eq_dec (S j) k) as [Dk|Dk];[unfold after;rewrite Dk;exact (running _ _ _ _ K (proj1 (proj2 E)))|apply Active;lia]. }
  pose proof (latched _ _ _ _ R (included _ _ _ M) Hit V C) as W.
  refine (conj Q (conj B _)).
  rewrite (Prf.on_trace _ _ _ _ _ L (proj1 (proj2 E)) I).
  apply (proj1 (PrfWriter.exact_value _ _ _ _ _ _ L)).
  apply (proj1 (ArbWriter.equivalent _ _ _ _ _ _ L)).
  apply (proj1 (ArbHistory.equivalent _ _ _ _ _ _ L)).
  unfold ArbHistory.produces. fold retire. rewrite Q.
  assert (ANZ:a<>0) by (rewrite <- Q,Tag;exact NZ).
  rewrite (proj2 (Z.eqb_neq _ _) ANZ).
  exact (keep _ _ _ _ _ _ _ K J ANZ W P).
Qed.
End WbRobValue.
