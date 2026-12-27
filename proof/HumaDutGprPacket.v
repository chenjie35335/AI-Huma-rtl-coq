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
From Huma Require Import HumaDutWbRobExclusive HumaDutWbRobPacket HumaDutGprCommit HumaDutArbReplay
 HumaDutExLoadReplay HumaDutGprAddr HumaDutUValue HumaDutFetchLine HumaDutCapture HumaDutCapture0.
From Huma Require Import HumaDutRobFlags HumaDutCsrIrq HumaDutGprOrigin HumaDutWbRobNonzero.
From Huma Require Import HumaDutWbRobOrdinary HumaDutGprOriginMatch
 HumaDutGprOriginCommit HumaDutChecker.
Module GprPacket.
Import Capture PhysicalPc.
Local Opaque GprAddr.rd UValue.write ExLoadReplay.read.
Theorem value start env snapshots k i y :
  DutTrace.legal start env snapshots (S k) -> (i<8)%nat ->
  Priority.event (env k) (env (S k)) (fst (snapshots k)) i ->
  WbRobOrdinary.contract snapshots k i y -> ExLoadReplay.read snapshots k i = y.
Proof.
  intros L I E P0.
  pose proof (WbRobOrdinary.value _ _ _ _ _ _ L E P0) as V.
  pose proof (DutEdge.previous _ _ _ _ L) as P.
  rewrite <- (ExLoadReplay.on_trace _ _ _ _ i P), <- (ArbReplay.exact_value _ _ _ _ i _ P),
    (ArbHistory.equivalent _ _ _ _ _ _ L),(ArbWriter.equivalent _ _ _ _ _ _ L),
    (PrfWriter.exact_value _ _ _ _ _ _ L), <- (Prf.on_trace _ _ _ _ _ L (proj1 (proj2 E)) I).
  exact V.
Qed.
Definition contract env (snapshots:nat->IFF) k i :=
  let prev := fst (snapshots k) in let st := fst (snapshots (S k)) in
  let x := GprOriginMatch.insn (GprOrigin.source snapshots k i) in let rd := GprAddr.rd st x in
  CsrIrq.taken prev = false /\ GprOriginCommit.consistent env snapshots k i /\
  GprOrigin.destination (GprOrigin.source snapshots k i) (RobFlags.exceptions prev i) (CsrIrq.taken prev) = rd /\
  (rd <> 0 -> exists y, UValue.write st x (prior prev i pc pc_in) = Some y /\ WbRobOrdinary.contract snapshots k i y).
Lemma reduce start env snapshots k :
  DutTrace.legal start env snapshots (S k) ->
  let prev := fst (snapshots k) in let st := fst (snapshots (S k)) in
  let i := Slots.slot (env (S k)) in
  Priority.event (env k) (env (S k)) prev i ->
  (CsrIrq.taken prev = false -> PhysicalChecker.matching prev st i) ->
  contract env snapshots k i -> GprCommit.contract snapshots k i.
Proof.
  intros L prev st i E I [N [C [D W]]].
  apply (proj2 (GprOriginCommit.equivalent _ _ _ _ L E C (I N))).
  split;[exact D|]. intro B. destruct (W B) as [y [V O]].
  rewrite (value _ _ _ _ _ _ L (proj1 (Slots.on_trace _ _ _ _ L)) E O). exact V.
Qed.
End GprPacket.
