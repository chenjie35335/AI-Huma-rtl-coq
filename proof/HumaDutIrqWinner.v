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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPc.
From Huma Require Import HumaDutTrapLogic HumaDutIrqTarget HumaDutTrapPriority HumaDutWbBase.
From Huma Require Import HumaCsr HumaCsrChecker HumaDutCauseCode HumaDutIrqEnabled
  HumaDutIrqAllow HumaDutIrqCandidates HumaDutIrqPack HumaDutIrqDeleg HumaDutEdge.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutIrqSources HumaDutCsrEvent HumaDutIrqVector.
Module IrqWinner.
Import IrqSources IrqCandidates IrqEnabled IrqAllow.
Lemma present st :
  (machine st mod 2^32 =? 0) = negb (any (mg st) || any (u st)).
Proof.
  destruct (decode_machine (enabled st) (deleg st) (gm st)) as [M S].
  fold (mask st) (machine st) (mg st) (u st) in M,S.
  rewrite <- M,<- S. apply machine_presence. apply band_mask.
  unfold enabled. rewrite <- Z.land_assoc. reflexivity.
Qed.
Lemma ref_number st : HumaCsrChecker.priority (candidates st) = Z.of_N (event_code (spec_event st)).
Proof.
  unfold candidates,spec_event. rewrite present,winner_code.
  destruct (decode_machine (enabled st) (deleg st) (gm st)) as [M S].
  destruct (decode_supervisor (enabled st) (deleg st) (gs st)) as [D E].
  fold (mask st) (machine st) (mg st) (u st) in M,S.
  fold (mask st) (supervisor st) (dg st) in D,E.
  destruct (any (mg st) || any (u st));cbn [negb];rewrite priority_code.
  - rewrite M,S. reflexivity.
  - rewrite D,E. reflexivity.
Qed.
Theorem reference start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  CsrIrq.cause st = Z.of_N (event_code (spec_event old)).
Proof.
  intros L old st. pose proof (IrqCandidates.on_trace _ _ _ _ L) as C. fold old st in C.
  rewrite <- ref_number. unfold CsrIrq.cause,CsrIrq.pending,HumaCsrChecker.priority,candidate_bit.
  rewrite C,!Reclaim.extract,!Z.mod_pow2_bits_low by lia. reflexivity.
Qed.
Lemma raised e : PhysicalEvent.raised (Z.of_N (event_code e)) = has_code e.
Proof.
  unfold PhysicalEvent.raised,has_code. destruct (event_code e);reflexivity.
Qed.
Lemma dut d st : observed d st -> IrqDeleg.valid st -> CsrIrq.taken st = true ->
  IrqVector.code st = Z.of_N (event_code (dut_event st)).
Proof.
  intros H V T. destruct (sources_match d st H V) as [M S].
  rewrite (CauseCode.result d st H T),M,S. fold (dut_event st). destruct (dut_event st);reflexivity.
Qed.
Definition open_window st := flag st 58457 = true.
Definition incoming st := any (mg st) || any (sg st).
Definition admits st := any (u st) = true -> incoming st = true.
Lemma taken d st : observed d st -> IrqDeleg.valid st ->
  CsrIrq.taken st = (flag st 58457 && incoming st).
Proof.
  intros H V. destruct (IrqSources.pending d st H V) as [M S].
  unfold CsrIrq.taken. rewrite M,S. reflexivity.
Qed.
Lemma presence st : incoming st = has_code (spec_event st) <-> admits st.
Proof.
  exact (irq_presence (source_m (enabled st)) (source_s (enabled st)) (source_s (deleg st))
    (gm st) (gs st) (global_enable _ _)).
Qed.
End IrqWinner.
