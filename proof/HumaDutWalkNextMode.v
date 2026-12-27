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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutLoadFetch HumaDutEdgeRetire.
From Huma Require Import HumaDutLoadCore HumaDutFetchLine HumaDutRobFlags HumaDutMemoryValid
  HumaDutCsrIrq HumaDutWalkBank2 HumaDutPriority HumaDutPc.
From Huma Require Import HumaDutFetchValid HumaDutWalkBank0 HumaDutWalkBank1.
From Huma Require Import HumaDutWalkNext HumaDutWalkNextBits HumaDutWalkNextPa
  HumaDutWalkTrace HumaDutWalkPorts HumaDutRetirement.
Import WalkNext LoadLogic.
From Huma Require Import HumaDutWalkNextStep HumaDutWalkNextGate HumaDutWalkNextRef
  HumaDutInterrupt HumaDutCsrEvent.
Import WalkGate WalkRef.
Module WalkMode.
(* Address obligations concern physical path provenance: the root query
   uses the low 20 bits of SATP, and the second query uses PTE1[29:10].
   Each VA index is a 10-bit field of the actual reference load/store
   effective address or the reference fetch PC. Bare needs no PTE history. *)
Definition records old st i :=
  (ask_d st = true -> bitSlice (data old i) 129 130 = 1 /\
    bitSlice (data old i) 97 129 = address st false true) /\
  (ask_d0 st = true -> bitSlice (data old i) 64 65 = 1 /\
    bitSlice (data old i) 32 64 = address st false false) /\
  (enabled_i st = true -> iv old i true = true /\
    bitSlice (fetch old i) 96 128 = address st true true) /\
  (ask_i0 st = true -> iv old i false = true /\
    bitSlice (fetch old i) 64 96 = address st true false) /\
  negb (FetchValid.fault old i) = ok st /\
  (ok st = true -> WalkPa.physical old i = fetch_pa st).
Definition bare old st i :=
  FetchValid.fault old i = false /\ WalkPa.physical old i = word st 104617.
Lemma bare_records old st i :
  mode st = false -> bare old st i -> records old st i.
Proof.
  intros M [F P].
  unfold records,ask_d,ask_d0,ask_i0,ok,fetch_pa,enabled_d,enabled_i.
  rewrite M,F. rewrite !andb_false_r. cbn [andb negb].
  repeat split; try discriminate; intro; exact P.
Qed.
Lemma lower d old st i :
  observed d st -> PhysicalGuard.active st ->
  CsrIrq.taken old = PhysicalEvent.raised (CsrIrq.cause st) ->
  CsrIrq.taken old = false -> records old st i -> WalkStep.records old st i.
Proof.
  intros H A C T (D & D0 & I & I0 & F & P).
  assert (N : PhysicalGuard.read d st 208728 false).
  { pose proof (tap_bit _ _ H 208728 160 14 ltac:(vm_compute;auto)) as K.
    now rewrite (Interrupt.selected _ _ H A), <- C, T in K. }
  assert (V : PhysicalGuard.read d st 104581 true) by
    exact (Frame.read_at _ _ H 104581 1 105 113 _ ltac:(vm_compute;auto) (proj1 A)).
  destruct (queries _ _ H V N) as (Q & Q0 & U & U0 & R).
  destruct (addresses _ _ H V N) as (B & B0 & W & W0 & K).
  unfold WalkStep.records. rewrite Q,Q0,U,U0,K,R,F.
  refine (conj _ (conj _ (conj _ (conj _ (conj eq_refl _))))).
  - intro X. rewrite (B X). exact (D X).
  - intro X. rewrite (B0 X). exact (D0 X).
  - intro X. rewrite (W X). exact (I X).
  - intro X. rewrite (W0 X). exact (I0 X).
  - unfold flag. rewrite R. destruct (ok st);[exact P|discriminate].
Qed.
Theorem refine start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) old i ->
  CsrIrq.arbitration old st -> CsrIrq.taken old = false ->
  records old st i -> Retirement.translation old st i.
Proof.
  intros L old st i E C T R. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  exact (WalkStep.refine _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L)) E T
    (lower d old st i H (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) (proj1 C) T R)).
Qed.
Theorem on_event start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) old i -> CsrIrq.arbitration old st ->
  (CsrIrq.taken old = false -> records old st i) ->
  forall n, (2<=n<=11)%nat -> WalkPorts.passes st n.
Proof.
  intros L old st i E C R n K. destruct (CsrIrq.taken old) eqn:T.
  - assert (U : Retirement.irq_port n) by (left;lia). exact (Retirement.interrupt _ _ _ _ L (conj T (eq_trans (eq_sym (proj1 C)) T)) n U).
  - destruct (Frame.at_edge _ _ _ _ L) as [d H].
    exact (WalkStep.on_event _ _ _ _ L E T
      (lower d old st i H (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) (proj1 C) T (R eq_refl)) n K).
Qed.
End WalkMode.
