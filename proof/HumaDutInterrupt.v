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
From Huma Require Import HumaDutReadTrace HumaDutCommit HumaDutReclaim HumaDutStoreBus HumaDutLoadCore
 HumaDutStoreDecode HumaDutLoadDecode HumaDutResultRd HumaDutReadRoute HumaDutFrame
 HumaDutCsrIrq HumaDutStqTrace HumaDutStq HumaDutNpcEvent.
Import LoadLogic.
Module Interrupt.
Lemma selected d st : Frame.observed d st -> PhysicalGuard.active st ->
  flag st 208728 = PhysicalEvent.raised (CsrIrq.cause st).
Proof.
  intros H [A _].
  pose proof (CsrIrq.code _ _ H) as C. pose proof (proj1 C) as B.
  pose proof (Frame.read_at _ _ H 208710 4 134 46 _ ltac:(vm_compute;auto) C) as X.
  assert (R : PhysicalGuard.read d st 208717 (PhysicalEvent.raised (CsrIrq.cause st))).
  { apply (Frame.compute _ _ H 208717 1 156 943 (VExprUniOp VUniOr (node 208710)) _
      ltac:(vm_compute;reflexivity)).
    unfold Frame.ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold Frame.rd in X. rewrite X.
    set (z:=CsrIrq.cause st) in *. PhysicalEvent.small_code z B. }
  assert (V : PhysicalGuard.read d st 104581 true) by
    exact (Frame.read_at _ _ H 104581 1 105 113 _ ltac:(vm_compute;auto) A).
  exact (ReadRoute.bit_value _ _ _ _ (gate_and d st H 208728 160 14 104581 208717 _ _
    ltac:(vm_compute;reflexivity) V R)).
Qed.
Lemma writes start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) prev i -> Commit.writes prev st i ->
  forall n, (67<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof.
  intros L st prev i E W. apply (WB.on_trace _ _ _ _ L). intro.
  apply (Priority.writeback _ _ _ _ L).
  destruct (DestTrace.on_trace _ _ _ _ i (DutEdge.previous _ _ _ _ L) (proj1 (proj2 E))
    (proj1 (Slots.on_trace _ _ _ _ L))) as [X Y].
  change (Priority.writes prev st i). unfold Priority.writes. fold prev in X,Y.
  rewrite X,Y. intros w trap addr result B.
  assert (w = Dest.write prev i) as ->.
  { change (Z.b2z (Dest.write prev i) = Z.b2z w) in B.
    destruct w,(Dest.write prev i);try reflexivity;discriminate B. }
  exact (W trap addr result).
Qed.
Definition both prev st :=
  CsrIrq.taken prev = true /\ PhysicalEvent.raised (CsrIrq.cause st) = true.
Theorem quiet start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  PhysicalGuard.active st -> both prev st ->
  Commit.writes prev st i /\ StoreBus.contract prev st i.
Proof.
  intros L st prev i A [D R].
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [p P].
  assert (IRQ : flag st 208728 = true) by (rewrite (selected d st H A);exact R).
  assert (Off : Dest.write prev i = false).
  { unfold Dest.write,Dest.live. rewrite (Reclaim.permission p prev P i (proj1 (Slots.on_trace _ _ _ _ L))).
    unfold Reclaim.enabled. rewrite D. now rewrite andb_false_r. }
  split.
  - intros trap a y T X Y.
    pose proof (proj2 (ResultRd.decode _ _ _ _ L A)) as Z. fold st in Z.
    unfold ResultRd.trapped in Z. rewrite IRQ in Z.
    pose proof (Retire.unique _ _ _ _ _ T Z) as F.
    destruct trap;[|discriminate]. rewrite Off. split;[reflexivity|intro K;exfalso;apply K;reflexivity].
  - assert (C : CsrIrq.arbitration prev st).
    { unfold CsrIrq.arbitration. rewrite D,R. split;congruence. }
    assert (N : word st 208728 <> 0) by (unfold flag in IRQ;apply Z.eqb_eq in IRQ;lia).
    pose proof (proj1 (NpcEvent.trap_dispatch _ _ _ _ L (CsrIrq.event _ _ _ _ L C) (or_introl N))) as B.
    fold prev in B. unfold StoreBus.contract,StqTrace.active,Stq.flush,StoreDecode.enabled,
      LoadDecode.writing,LoadDecode.accepted. rewrite IRQ.
    assert (Q : flag prev 89879 = true) by (unfold flag;rewrite B;reflexivity).
    rewrite Q. rewrite andb_false_r. split; [reflexivity|discriminate].
Qed.
Theorem on_trace start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  both prev st -> forall n, (In n [18;21;22;23] \/ 67<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof.
  intros L st prev B n N. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (HumaDutReadTrace.ReadTrace.active_dec _ _ H) as [A|Q].
  - destruct (quiet _ _ _ _ L A B) as [W S]. destruct N as [N|N].
    + exact (StoreBus.step _ _ _ _ L A S n N).
    + exact (writes _ _ _ _ L (proj1 (EdgeRetire.active_iff _ _ _ _ L) A) W n N).
  - apply Forall_forall. intros p Y. apply (proj1 (Forall_forall _ _) (PhysicalGuard.disabled _ _ _ _ L Q)).
    apply in_concat. exists (nth n checker_ports []). split;[|exact Y]. apply nth_In.
    change (n<71)%nat. cbn in N. lia.
Qed.
End Interrupt.
Print Assumptions Interrupt.on_trace.
