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
From Huma Require Import HumaDutIrqSources HumaDutIrqWinner HumaDutIrqWindow HumaDutIrqRoute
 HumaDutPriority HumaDutModeRef HumaDutIrqVector HumaDutInterrupt HumaDutCsrEvent.
Module IrqExact.
Import IrqSources IrqWinner IrqRoute.
Definition aligned st := any (mg st) = true \/ any (u st) = false.
Lemma compare_m st : has_code (spec_event st) = true ->
  (any (mg st) = negb (to_s (spec_event st)) <-> aligned st).
Proof.
  intro R. unfold spec_event in *. rewrite (direction _ _ _ R).
  unfold aligned. destruct (any (mg st)),(any (u st));cbn;intuition discriminate.
Qed.
Lemma compare_event e f : has_code e = true -> has_code f = true ->
  ((is_m e = negb (to_s f) /\ Z.of_N (event_code e) = Z.of_N (event_code f)) <-> e = f).
Proof.
  destruct e,f; cbn [is_m to_s event_code negb];intros A B;try discriminate A;try discriminate B;
    split;[intros [_ Y];apply N2Z.inj in Y;subst;reflexivity|intros Y;injection Y as ->;auto|
      intros [Y _];discriminate Y|discriminate|intros [Y _];discriminate Y|discriminate|
      intros [_ Y];apply N2Z.inj in Y;subst;reflexivity|intros Y;injection Y as ->;auto].
Qed.
Lemma dut_code m s : has_code (dut_irq m s) = any m || any s.
Proof. destruct m as [[] [] []],s as [[] [] []];reflexivity. Qed.
Section Trace.
Variables (start:State) (env:nat->State) (snapshots:nat->IFF) (j i:nat).
Hypothesis L : DutTrace.legal start env snapshots (S j).
Let old := fst (snapshots j).
Let st := fst (snapshots (S j)).
Hypothesis E : Priority.event (env j) (env (S j)) old i.
Lemma samples : CsrIrq.taken old = incoming old /\
  PhysicalEvent.raised (CsrIrq.cause st) = has_code (spec_event old).
Proof.
  destruct (IrqWindow.event _ _ _ _ i L E) as [V G].
  destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
  split.
  - rewrite (taken d old H V). unfold open_window in G. fold old in G. rewrite G. reflexivity.
  - unfold st. rewrite (reference _ _ _ _ L). apply raised.
Qed.
Theorem presence_iff :
  CsrIrq.taken old = PhysicalEvent.raised (CsrIrq.cause st) <-> admits old.
Proof. destruct samples as [A B]. rewrite A,B. apply presence. Qed.
Theorem accepted : CsrIrq.taken old = true -> Interrupt.both old st.
Proof.
  intro T. split;[exact T|]. rewrite <- (proj2 presence_iff);[exact T|].
  intro. rewrite <- (proj1 samples). exact T.
Qed.
Theorem route : CsrIrq.taken old = true ->
  (flag old 56995 = negb (ModeRef.delegate st) <-> aligned old).
Proof.
  intro T. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
  pose proof (proj2 (accepted T)) as R. rewrite (proj2 samples) in R.
  pose proof (IrqRoute.delegate _ _ _ _ L) as D. fold old st in D.
  rewrite (proj1 (IrqSources.pending d old H (proj1 (IrqWindow.event _ _ _ _ i L E)))),D.
  exact (compare_m old R).
Qed.
Theorem exact_domain : CsrIrq.taken old = true ->
  ((flag old 56995 = negb (ModeRef.delegate st) /\ IrqVector.code old = CsrIrq.cause st) <->
    domain old = true).
Proof.
  intro T. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
  pose proof (proj1 (IrqWindow.event _ _ _ _ i L E)) as V.
  pose proof (proj2 (accepted T)) as R. rewrite (proj2 samples) in R.
  assert (F : has_code (dut_event old) = true).
  { unfold dut_event. rewrite dut_code. rewrite (proj1 samples) in T. exact T. }
  pose proof (IrqRoute.delegate _ _ _ _ L) as D. fold old st in D.
  pose proof (reference _ _ _ _ L) as C. fold old st in C.
  rewrite (proj1 (IrqSources.pending d old H V)),D,(IrqWinner.dut d old H V T),C.
  rewrite <- (machine (mg old) (sg old)). fold (dut_event old).
  rewrite (compare_event _ _ F R). apply agreement.
Qed.
End Trace.
End IrqExact.
