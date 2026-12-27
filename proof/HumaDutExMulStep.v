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
From Huma Require Import HumaDutExMul HumaDutExMulResult HumaDutExMulInsert HumaDutExMulTrace
  HumaDutExMulAccept HumaDutExMulReady HumaDutExMulComplete.
From Huma Require HumaMul.
Module ExMulStep.
Import ExMulInsert ExMulResult.
(* When no previous entry is kept, the newly accepted result becomes
   the oldest entry and completes on the following unflushed cycle. *)
Section Edge.
Variables st a after : State.
Hypotheses (T:PrfEdge.timing st after) (J:observed a after) (N:flag after 53563 = false).
Lemma transfer0 : flag st 56683 = true -> word st 56678 = 0 ->
  ExMulTrace.transfer0 st after.
Proof.
  intros A K. pose proof T as D. destruct D as (d & b & H & _).
  pose proof (ExMulAccept.push0 d st H ExMulAccept.p0 (or_introl eq_refl)
      ExMulAccept.valid0 A K) as I.
  pose proof (ExMulReady.started st after ExMulReady.p0 T ExMulReady.table0 valid00
      (ExMulReady.fresh_bit (word st 324545) (word st 236242) (word st 236259)
        (word st 236241) (word st 52739)) I) as B.
  destruct (ExMulComplete.done a after J ExMulComplete.p0 ExMulComplete.checked0
    (ExMul.pipe0 a after J) N B) as [S C].
  change (flag after 56645 = true) in S. unfold ExMulTrace.transfer0.
  rewrite S. exact (conj C I).
Qed.
Lemma transfer2 : flag st 56765 = true -> word st 56760 = 0 ->
  ExMulTrace.transfer2 st after.
Proof.
  intros A K. pose proof T as D. destruct D as (d & b & H & _).
  pose proof (ExMulAccept.push0 d st H ExMulAccept.p2 (or_intror eq_refl)
      ExMulAccept.valid2 A K) as I.
  pose proof (ExMulReady.started st after ExMulReady.p2 T ExMulReady.table2 valid20
      (ExMulReady.fresh_bit (word st 324233) (word st 236764) (word st 236781)
        (word st 236763) (word st 52826)) I) as B.
  destruct (ExMulComplete.done a after J ExMulComplete.p2 ExMulComplete.checked2
    (ExMul.pipe2 a after J) N B) as [S C].
  change (flag after 56729 = true) in S. unfold ExMulTrace.transfer2.
  rewrite S. exact (conj C I).
Qed.
End Edge.
Theorem trace0 start env snapshots j c :
  DutTrace.legal start env snapshots (S j) -> DutTrace.signal (env j) reset_n_id 1 1 ->
  let st := fst (snapshots j) in let after := fst (snapshots (S j)) in
  word st 236250 = HumaMul.code c -> flag st 236254 = false ->
  flag st 56683 = true -> word st 56678 = 0 -> flag after 53563 = false ->
  flag after 56672 = true /\
  word after 53437 = HumaMul.expected c (word st 236262) (word st 236264) /\
  bitSlice (word after 53201) 146 153 = word st 236242.
Proof.
  intros L R st after F W A K N. destruct (Frame.at_edge _ _ _ _ L) as [a J].
  pose proof (transfer0 _ _ _ (PrfEdge.running _ _ _ _ L R) J N A K) as X.
  exact (conj (proj1 X) (ExMulTrace.trace0 _ _ _ _ c L R F W X)).
Qed.
Theorem trace2 start env snapshots j c :
  DutTrace.legal start env snapshots (S j) -> DutTrace.signal (env j) reset_n_id 1 1 ->
  let st := fst (snapshots j) in let after := fst (snapshots (S j)) in
  word st 236772 = HumaMul.code c -> flag st 236776 = false ->
  flag st 56765 = true -> word st 56760 = 0 -> flag after 53563 = false ->
  flag after 56756 = true /\
  word after 53444 = HumaMul.expected c (word st 236784) (word st 236786) /\
  bitSlice (word after 53218) 146 153 = word st 236764.
Proof.
  intros L R st after F W A K N. destruct (Frame.at_edge _ _ _ _ L) as [a J].
  pose proof (transfer2 _ _ _ (PrfEdge.running _ _ _ _ L R) J N A K) as X.
  exact (conj (proj1 X) (ExMulTrace.trace2 _ _ _ _ c L R F W X)).
Qed.
End ExMulStep.
