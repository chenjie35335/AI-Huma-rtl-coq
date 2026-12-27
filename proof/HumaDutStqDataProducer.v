From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
Import StqUpdate StqWrite StqTrace.
From Huma Require Import HumaDutStqDataPrf HumaDutStqDataSelect HumaDutReadZero
  HumaDutArb HumaDutArbGate HumaDutArbMerge HumaDutArbMarks HumaDutArbEnable.
Import ReadZero Arb StqDataSelect.
From Huma Require Import HumaDutStqDataPath HumaDutReadRoute.
Import StqDataPath ArbMarks.
From Huma Require Import HumaDutStqDataForward HumaDutStqDataMerge HumaDutStqDataIssue
 HumaDutStqDataLive HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfBank HumaDutPrfHistory
 HumaDutPrfWriter HumaDutArbTable HumaDutArbHistory HumaDutArbWriter HumaDutArbReplay.
Import StqDataMerge StqDataForward.
Module StqDataProducer.
Local Opaque PrfUpdate.rows live_producers Arb.ports.
Lemma row a : 0 <= a < 128 ->
  exists r, nth_error PrfUpdate.rows (Z.to_nat a) = Some r /\ PrfEdge.certified r.
Proof.
  intro A. destruct (ArbTable.all_rows (Z.to_nat a) ltac:(lia)) as (r & ps & R & _).
  exists r. exact (conj R (proj1 (Forall_forall _ _) PrfUpdate.checked _ (nth_error_In _ _ R))).
Qed.
Lemma raw st a r : nth_error PrfUpdate.rows (Z.to_nat a) = Some r ->
  PrfBank.read st a = PrfEdge.old st r.
Proof.
  intro R. unfold PrfBank.read. rewrite PrfUpdate.layout.
  apply nth_error_nth. rewrite nth_error_map,R. reflexivity.
Qed.
(* The 18 registered forwarding comparators compare against exactly the
   write ports updating the array on this edge. *)
Lemma edge start env snapshots j a :
  DutTrace.legal start env snapshots (S j) -> DutTrace.signal (env j) reset_n_id 1 1 ->
  0 <= a < 128 ->
  let st := fst (snapshots j) in
  PrfBank.read (fst (snapshots (S j))) a =
  if late st a then Arb.merge st a Arb.ports else PrfBank.read st a.
Proof.
  intros L X A st. destruct (row _ A) as (r & R & C).
  destruct (ArbTable.circuit _ _ A R) as [ps W].
  destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
  rewrite (raw _ _ _ R),(raw st _ _ R).
  rewrite (PrfEdge.advance _ _ _ (PrfEdge.running _ _ _ _ L X) C).
  fold st. unfold PrfEdge.update,late. rewrite (ArbEnable.enable_value d st H _ _ _ A W),
    (ArbMerge.data_value d st H _ _ _ A C W). reflexivity.
Qed.
(* An accepted issued operand with a nonzero physical tag can thus be
   read directly from producer histories, including simultaneous hits. *)
Lemma history start env snapshots j a :
  DutTrace.legal start env snapshots (S j) -> 0 < a < 128 ->
  PrfBank.read (fst (snapshots (S j))) a = ArbReplay.replay snapshots a j.
Proof.
  intros L A. assert (U:0<=a<128) by lia. destruct (row _ U) as (r & R & C).
  rewrite (raw _ _ _ R),(PrfHistory.latest_value _ _ _ _ _ L C).
  pose proof (DutEdge.previous _ _ _ _ L) as T. symmetry.
  apply (proj1 (ArbReplay.latest _ _ _ _ _ _ T)).
  apply (proj2 (ArbHistory.trace _ _ _ _ a _ T ltac:(lia))).
  exact (ArbWriter.transfer _ _ _ _ (ArbWriter.trace _ _ _ _ _ _ L U R)
    (PrfWriter.witness _ _ _ _ _ L C)).
Qed.
Definition from_sources st a recent :=
  if fast st a then Z.lor (if late st a then recent else 0) (merged st a live_producers)
  else recent.
Lemma forward_value st a :
  from_sources st a (if late st a then Arb.merge st a Arb.ports else PrfBank.read st a) =
  if late st a || fast st a then bypass st a else PrfBank.read st a.
Proof.
  unfold from_sources,bypass. destruct (late st a) eqn:L, (fast st a) eqn:F;try reflexivity.
  - unfold fast in F. now rewrite (empty _ _ _ F),Z.lor_0_r.
  - rewrite <- late_hit in L. rewrite <- late_value. now rewrite (empty _ _ _ L).
Qed.
Definition result (snapshots:nat->IFF) j s :=
  let st := fst (snapshots j) in let a:=StqDataPrf.tagno st (rf s) in
  if omit st s then 0 else from_sources st a (ArbReplay.replay snapshots a j).
Theorem producer start env snapshots j s :
  DutTrace.legal start env snapshots (S j) -> StqDataIssue.supported s ->
  DutTrace.signal (env j) reset_n_id 1 1 ->
  selected (fst (snapshots j)) s = result snapshots j s.
Proof.
  intros L K X. pose proof (DutEdge.previous _ _ _ _ L) as T.
  destruct (Frame.at_edge _ _ _ _ T) as [d H].
  set (st:=fst (snapshots j)). destruct (outputs d st H _ K) as [F V].
  unfold selected,result. fold st. rewrite F,V.
  destruct (omit st s) eqn:O;[reflexivity|].
  destruct (StqDataIssue.checked _ K) as [_ [[P _] _]].
  pose proof (proj1 (good_tap _ _ H 7 _ ltac:(lia) P)) as B.
  set (a:=StqDataPrf.tagno st (rf s)).
  change (0<=a<128) in B. unfold omit in O. apply orb_false_iff in O as [_ O].
  apply Z.eqb_neq in O. fold a in O.
  rewrite <- (history _ _ _ _ a L ltac:(lia)), (edge _ _ _ _ a L X B).
  symmetry. exact (forward_value st a).
Qed.
End StqDataProducer.
