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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank0
  HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutEdgeRetire HumaDutCapture HumaDutCapture0 HumaDutCapture1 HumaDutCapture2
  HumaDutCapture3 HumaDutWb HumaDutWbSelect HumaDutStoreTrace HumaDutPc
  HumaDutCsrTrace HumaDutCsrEvent HumaStore LatestVisibleWrite.
From Huma Require Import HumaDutEdge.
From Huma Require Import HumaDutPriority HumaDutDest HumaDutDestTrace
  HumaDutLoadTrace HumaDutLoadFetch HumaDutLoadHistory HumaDutLoadAddress.
Import Bus Capture.
Module Commit.
Definition loads prev st i :=
  prior prev i ld_en ld_en_in = Z.b2z (LoadHistory.fire st i) /\
  (LoadHistory.fire st i = true ->
    prior prev i ld_addr ld_addr_in = LoadAddress.address st /\
    prior prev i ld_width ld_width_in = LoadHistory.bits (LoadHistory.key (LoadFetch.raw st i))).
Definition writes prev st i :=
  let dst := Dest.dest prev i in
  let data := source st i rd_data in
  forall trap addr result,
  DutTrace.signal st 100663 1 (Z.b2z trap) ->
  DutTrace.signal st 100712 5 addr ->
  DutTrace.signal st 99998 63 result ->
  WB.destination (Dest.write prev i) (dst mod 32) = WB.destination (negb trap) addr /\
  (WB.destination (negb trap) addr <> 0 ->
    data = result mod 2^32 /\ DutTrace.signal st (WbSelect.next_id addr) 32 data).
Definition contract prev st i :=
  writes prev st i /\ loads prev st i /\ Priority.stores prev st i /\
  Priority.flow prev st i /\ PhysicalCsr.contract st i.
Theorem step start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  (Priority.event (env j) (env (S j)) prev i -> contract prev st i) ->
  forall n, (17<=n<=61 \/ 67<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof.
  intros L st prev i Q n R. pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
  assert (P : In n [17;19;20]%nat \/ Priority.priority n) by
    (unfold Priority.priority;cbn;lia).
  destruct P as [P|P].
  - refine (LoadHistory.trace _ _ _ _ L _ n P). intro A.
    destruct (Q (proj1 (EdgeRetire.active_iff _ _ _ _ L) A)) as [_ [F _]].
    destruct (LoadTrace.columns st i I) as [X [Y Z]].
    change (LoadHistory.history_ok st i). unfold LoadHistory.history_ok.
    rewrite <- X, <- Y, <- Z, (previous _ _ _ _ _ _ _ L ld_en_ff),
      (previous _ _ _ _ _ _ _ L ld_addr_ff), (previous _ _ _ _ _ _ _ L ld_width_ff).
    exact F.
  - refine (Priority.step _ _ _ _ L _ n P). intro E.
    destruct (Q E) as [W [_ F]]. split; [|exact F].
    destruct (DestTrace.on_trace _ _ _ _ i (DutEdge.previous _ _ _ _ L) (proj1 (proj2 E)) I) as [X Y].
    change (Priority.writes prev st i). unfold Priority.writes. fold prev in X,Y. rewrite X,Y. intros w trap addr result B.
    assert (w = Dest.write prev i) as ->.
    { change (Z.b2z (Dest.write prev i) = Z.b2z w) in B.
      destruct w,(Dest.write prev i);try reflexivity;discriminate B. }
    exact (W trap addr result).
Qed.
End Commit.
Print Assumptions Commit.step.
