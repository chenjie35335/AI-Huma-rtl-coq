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
From Huma Require Import HumaDutTrapLogic.
From Huma Require Import HumaDutTrapLogic HumaDutTrapPriority HumaDutCapture
  HumaDutFenceBank HumaDutFence HumaDutEdge HumaDutPriority.
From Huma Require Import HumaDutFenceNextControl HumaDutWbBase HumaDutInput.
From Huma Require Import HumaDutFenceNextOrder HumaDutFenceNextDecode.
From Huma Require Import HumaDutFenceNextSlot HumaDutIrqFront HumaDutIrqExact
 HumaDutLoadHistory HumaDutReadTree HumaDutLoadFetch HumaDutFetchLine HumaDutModeTrace.
From Huma Require HumaStoreChecker.
From Huma Require Import HumaDutFenceNextFetch HumaDutModeNextLegal HumaDutModeNextFault
 HumaDutRobWrite HumaDutInterrupt.
From Huma Require Import HumaDutFenceNextDenied HumaDutNoWrite HumaDutChecker
  HumaDutMatchReplay HumaDutCsrEvent.
Module FenceEntry.
Import RobFlags LoadDecode FenceFetch.
(* The only per-entry data used besides the shared instruction match are
   the five type bits and the page fault and illegal flags. *)
Definition fields old i k :=
  kind old i = k /\ on old i 15 = false /\ on old i 14 = false /\
  on old i 13 = false /\ on old i 12 = false.
Definition layout old i :=
  let x := NoWrite.insn old i in
  (LoadHistory.key x = 0x000f -> fields old i 8) /\
  (LoadHistory.key x = 0x100f -> fields old i 13) /\
  (sf_key x = 0x12000073 -> permitted (TrapLogic.mode old) (word old 235490) = true ->
    fields old i 12).
Definition alignment old st i :=
  CsrIrq.taken old = false -> accepted st = true -> layout old i.
Lemma clear old i k : FenceSlot.barrier k -> fields old i k -> exceptions old i = false.
Proof.
  intros W [K [A [B [C D]]]]. unfold exceptions. rewrite A,B,C,D,K.
  destruct W as [->|[->| ->]];reflexivity.
Qed.
Theorem contract start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) old i ->
  PhysicalChecker.matching old st i ->
  alignment old st i -> FenceTrace.contract st i.
Proof.
  intros L old st i V M A. apply (FenceFetch.contract _ _ _ _ L V).
  intros T E.
  assert (P : forall k, FenceSlot.barrier k -> fields old i k -> commit old i k).
  { intros k W F. split;[exact (proj1 F)|].
    refine (FenceDenied.synchronous _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L)) V _ (clear _ _ _ W F)).
    fold old. rewrite (proj1 F). exact W. }
  assert (J : NoWrite.insn old i = FetchLine.instruction old i) by exact (M (or_intror E)).
  fold old i. rewrite <- J.
  destruct (A T E) as [X [Y Z0]].
  split;[|split].
  - intro H. exact (P 8 (or_introl eq_refl) (X H)).
  - intro H. exact (P 13 (or_intror (or_introl eq_refl)) (Y H)).
  - intros H D. exact (P 12 (or_intror (or_intror eq_refl)) (Z0 H D)).
Qed.
Theorem on_trace start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let i := Slots.slot (env (S j)) in
  (Priority.event (env j) (env (S j)) old i ->
    MatchReplay.instruction_path snapshots j i /\ alignment old st i) ->
  forall n, (12<=n<=16)%nat -> PhysicalEvent.passes st n.
Proof.
  intros L old st i R n N.
  apply (PhysicalEvent.when_active _ _ _ _ n L ltac:(lia)).
  intro A. pose proof (proj1 (EdgeRetire.active_iff _ _ _ _ L) A) as V.
  destruct (R V) as [M Q].
  exact (FenceTrace.check _ _ _ _ L
    (contract _ _ _ _ L V (proj2 (MatchReplay.reduction _ _ _ _ L V) M) Q) n N).
Qed.
End FenceEntry.
