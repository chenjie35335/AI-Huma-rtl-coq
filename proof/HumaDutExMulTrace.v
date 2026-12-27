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
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutExMulCore HumaDutExMulResult HumaDutExMulPipe HumaDutExMulInsert
  HumaDutExMulCapture HumaDutStatusBits.
From Huma Require HumaMul.
Module ExMulTrace.
Import ExMulInsert ExMulResult StatusBits.
(* An issued multiply is written to one of the two physical slots.  The
   following predicates describe selection of that same slot on the next
   edge. They are local datapath guards, not claims of unconditional
   progress through a flush or a stalled execution port. *)
Definition transfer0 st after := flag after 56672 = true /\
  injected st (if flag after 56645 then slot00 else slot01).
Definition transfer2 st after := flag after 56756 = true /\
  injected st (if flag after 56729 then slot20 else slot21).
Section Path.
Variables st a after : State.
Hypothesis T:PrfEdge.timing st after.
Hypothesis J:observed a after.
Theorem port0 c : word st 236250 = HumaMul.code c -> flag st 236254 = false ->
  transfer0 st after ->
  routed after 53201 53437 (HumaMul.expected c (word st 236262) (word st 236264)) (word st 236242).
Proof.
  intros F W [M I]. pose proof (ExMulPipe.port0 a after J M) as Q.
  destruct (ExMulCapture.p0 st after T) as (U & V & Y & Z).
  destruct T as (d & b & H & D & _).
  assert (A:field (word st 236250) 0 2 = HumaMul.code c) by (rewrite F;destruct c;reflexivity).
  pose proof (ExMulCore.exact_result _ _ H _ c D ExMulCore.checked0 A W) as R.
  change (word st 324545 = HumaMul.expected c (word st 236262) (word st 236264)) in R.
  pose proof (projection80 (word st 324545) (word st 236242) (word st 236259) (word st 236241) (word st 52739)
    (proj1 (PhysicalPc.get _ _ H 324545 32 118 335 ltac:(vm_compute;auto)))
    (proj1 (PhysicalPc.get _ _ H 236242 7 849 270 ltac:(vm_compute;auto)))) as [B C].
  destruct (flag after 56645).
  - pose proof (selected _ _ H _ valid00 I) as L.
    change (word st 56699 = packet80 (word st 324545) (word st 236242) (word st 236259) (word st 236241) (word st 52739)) in L.
    rewrite U,V,L,B,C,R in Q. exact Q.
  - pose proof (selected _ _ H _ valid01 I) as L.
    change (word st 56711 = packet80 (word st 324545) (word st 236242) (word st 236259) (word st 236241) (word st 52739)) in L.
    rewrite Y,Z,L,B,C,R in Q. exact Q.
Qed.
Theorem port2 c : word st 236772 = HumaMul.code c -> flag st 236776 = false ->
  transfer2 st after ->
  routed after 53218 53444 (HumaMul.expected c (word st 236784) (word st 236786)) (word st 236764).
Proof.
  intros F W [M I]. pose proof (ExMulPipe.port2 a after J M) as Q.
  destruct (ExMulCapture.p2 st after T) as (U & V & Y & Z).
  destruct T as (d & b & H & D & _).
  assert (A:field (word st 236772) 0 2 = HumaMul.code c) by (rewrite F;destruct c;reflexivity).
  pose proof (ExMulCore.exact_result _ _ H _ c D ExMulCore.checked2 A W) as R.
  change (word st 324233 = HumaMul.expected c (word st 236784) (word st 236786)) in R.
  pose proof (projection80 (word st 324233) (word st 236764) (word st 236781) (word st 236763) (word st 52826)
    (proj1 (PhysicalPc.get _ _ H 324233 32 118 348 ltac:(vm_compute;auto)))
    (proj1 (PhysicalPc.get _ _ H 236764 7 849 792 ltac:(vm_compute;auto)))) as [B C].
  destruct (flag after 56729).
  - pose proof (selected _ _ H _ valid20 I) as L.
    change (word st 56783 = packet80 (word st 324233) (word st 236764) (word st 236781) (word st 236763) (word st 52826)) in L.
    rewrite U,V,L,B,C,R in Q. exact Q.
  - pose proof (selected _ _ H _ valid21 I) as L.
    change (word st 56796 = packet80 (word st 324233) (word st 236764) (word st 236781) (word st 236763) (word st 52826)) in L.
    rewrite Y,Z,L,B,C,R in Q. exact Q.
Qed.
End Path.
Theorem trace0 start env snapshots j c :
  DutTrace.legal start env snapshots (S j) -> DutTrace.signal (env j) reset_n_id 1 1 ->
  let st := fst (snapshots j) in let after := fst (snapshots (S j)) in
  word st 236250 = HumaMul.code c -> flag st 236254 = false -> transfer0 st after ->
  word after 53437 = HumaMul.expected c (word st 236262) (word st 236264) /\
  bitSlice (word after 53201) 146 153 = word st 236242.
Proof.
  intros L N. destruct (Frame.at_edge _ _ _ _ L) as [a J].
  exact (port0 _ _ _ (PrfEdge.running _ _ _ _ L N) J c).
Qed.
Theorem trace2 start env snapshots j c :
  DutTrace.legal start env snapshots (S j) -> DutTrace.signal (env j) reset_n_id 1 1 ->
  let st := fst (snapshots j) in let after := fst (snapshots (S j)) in
  word st 236772 = HumaMul.code c -> flag st 236776 = false -> transfer2 st after ->
  word after 53444 = HumaMul.expected c (word st 236784) (word st 236786) /\
  bitSlice (word after 53218) 146 153 = word st 236764.
Proof.
  intros L N. destruct (Frame.at_edge _ _ _ _ L) as [a J].
  exact (port2 _ _ _ (PrfEdge.running _ _ _ _ L N) J c).
Qed.
End ExMulTrace.
