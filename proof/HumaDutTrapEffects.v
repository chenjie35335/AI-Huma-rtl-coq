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
From Huma Require Import HumaDutCommit HumaDutChecker HumaDutReadTrace HumaDutWalkPorts
  HumaDutWalkTrace HumaDutFence HumaDutCsrPrecise HumaDutCsrIrq HumaDutRobWrite
  HumaDutWritePath HumaDutInterrupt HumaDutLdEnable HumaDutLdStep HumaDutLdRefine HumaDutStoreBus HumaDutStqProtocol
  HumaDutNpcFetch HumaDutRs2 HumaDutStqTrace HumaDutStqHistory HumaDutStqWrite
  HumaDutStoreDecode HumaDutStoreDecodeData HumaDutFetchLine HumaDutLoadDecode.
Import Bus Capture StqTrace StqHistory StqWrite StqProtocol.
From Huma Require Import HumaDutLoadCore HumaDutFrame HumaDutNpcEvent HumaDutStq HumaDutStore.
Import LoadLogic.
From Huma Require Import HumaDutUpstream HumaDutRobMask HumaDutRobFlags HumaDutResultRd.
Module TrapEffects.
(* A fault bit or ECALL inhibits writes directly. A bare EBREAK needs
   its decoded destination to be disabled or zero. *)
Definition decoder prev :=
  CsrIrq.taken prev = false -> RobFlags.exceptions prev 0 = false ->
    RobWrite.breakpoint prev 0.
Lemma no_write start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) prev i ->
  CsrIrq.arbitration prev st -> LdEnable.trap prev = true ->
  decoder prev -> Commit.writes prev st i.
Proof.
  intros L st prev i E C T K.
  pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as A.
  destruct (CsrIrq.taken prev) eqn:D.
  - exact (proj1 (Interrupt.quiet _ _ _ _ L A (conj D (eq_trans (eq_sym (proj1 C)) D)))).
  - unfold LdEnable.trap in T. rewrite D in T. change (CsrIrq.synchronous prev = true) in T.
    pose proof (eq_trans (eq_sym (proj2 C D)) T) as B.
    assert (N : word st 99521 <> 0) by (unfold flag in B;apply Z.eqb_eq in B;lia).
    pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
    pose proof (proj1 (NpcEvent.trap_slot _ _ _ _ i L I (CsrIrq.event _ _ _ _ L C)
      (or_intror N) (proj2 (proj2 E)))) as U.
    pose proof (DutEdge.previous _ _ _ _ L) as V.
    pose proof (RobMask.on_trace _ _ _ _ i V I (proj2 (proj2 E))) as W.
    fold prev in W. rewrite U in W.
    assert (Off : Dest.write prev i = false).
    { rewrite U,W. destruct (RobFlags.exceptions prev 0) eqn:R.
      - unfold RobMask.writes. rewrite R. now rewrite andb_false_r.
      - destruct (Frame.at_edge _ _ _ _ V) as [p P].
        exact (RobWrite.suppressed p prev P T (K D R)). }
    intros trap a y S X Y.
    pose proof (proj2 (ResultRd.decode _ _ _ _ L A)) as Z. fold st in Z.
    unfold ResultRd.trapped in Z. rewrite B,orb_true_r in Z.
    pose proof (Retire.unique _ _ _ _ _ S Z) as F.
    destruct trap;[|discriminate]. rewrite Off. split;[reflexivity|intro J;exfalso;apply J;reflexivity].
Qed.
Theorem on_trace start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  CsrIrq.arbitration prev st -> LdEnable.trap prev = true -> decoder prev ->
  forall n, (17<=n<=23 \/ 67<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof.
  intros L st prev C T K n R. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (ReadTrace.active_dec _ _ H) as [A|Q].
  - pose proof (proj1 (EdgeRetire.active_iff _ _ _ _ L) A) as E.
    assert (P : (In n [17;19;20] \/ In n [18;21;22;23] \/ 67<=n<=70)%nat) by (cbn;lia).
    destruct P as [P|[P|P]].
    + refine (LoadHistory.trace _ _ _ _ L _ n P). intro B.
      set (i := Slots.slot (env (S j))).
      destruct (LoadTrace.columns st i (proj1 (Slots.on_trace _ _ _ _ L))) as [X [Y Z]].
      change (LoadHistory.history_ok st i). unfold LoadHistory.history_ok.
      rewrite <- X, <- Y, <- Z, (previous _ _ _ _ _ _ _ L ld_en_ff),
        (previous _ _ _ _ _ _ _ L ld_addr_ff), (previous _ _ _ _ _ _ _ L ld_width_ff).
      apply (LdRefine.on_trace _ _ _ _ L E C). fold prev. congruence.
    + exact (StoreBus.step _ _ _ _ L A (Upstream.trap_store _ _ _ _ L A C T) n P).
    + exact (Interrupt.writes _ _ _ _ L E (no_write _ _ _ _ L E C T K) n P).
  - apply Forall_forall. intros p Y. apply (proj1 (Forall_forall _ _) (PhysicalGuard.disabled _ _ _ _ L Q)).
    apply in_concat. exists (nth n checker_ports []). split;[|exact Y]. apply nth_In.
    change (n<71)%nat. lia.
Qed.
End TrapEffects.
