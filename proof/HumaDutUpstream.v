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
From Huma Require HumaDutGprData.
Module Upstream.
Lemma store_fire start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  PhysicalGuard.active st -> CsrIrq.arbitration prev st ->
  fires st i = stores (raw_key st i) && negb (LdEnable.trap prev).
Proof.
  intros L st prev i A [I S]. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (LdStep.irq d st H A) as Q. rewrite <- I in Q.
  unfold fires,LdEnable.trap. destruct (CsrIrq.taken prev) eqn:T.
  - unfold LoadDecode.accepted. rewrite Q. cbn [negb andb orb]. now rewrite andb_false_r.
  - rewrite (S eq_refl). cbn [orb]. destruct (stores (raw_key st i)) eqn:K.
    + destruct (LoadDecode.accepted st) eqn:E.
      * assert (B : LoadDecode.store st = true).
        { pose proof (LoadFetch.fetch _ _ _ _ L A) as F. fold st i in F. rewrite E in F.
          unfold LoadDecode.store,hit. rewrite LoadHistory.canonical,F. exact K. }
        rewrite (LdRefine.vector d st H A E (or_intror B)). reflexivity.
      * destruct (flag st 99521) eqn:Y; [reflexivity|].
        pose proof (NpcFetch.normal_fetch d st H A
          (LdStep.zero d st H 208728 160 14 ltac:(vm_compute;auto) Q)
          (LdStep.zero d st H 99521 831 429 ltac:(vm_compute;auto) Y)) as Z0.
        unfold LoadDecode.accepted in E. rewrite Q in E. unfold flag in E. rewrite Z0 in E. discriminate.
    + now rewrite andb_false_r.
Qed.
Lemma trap_store start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  PhysicalGuard.active st -> CsrIrq.arbitration prev st ->
  LdEnable.trap prev = true -> StoreBus.contract prev st i.
Proof.
  intros L st prev i A C T.
  pose proof (store_fire _ _ _ _ L A C) as X. fold st prev i in X. rewrite T,andb_false_r in X.
  pose proof (eq_trans (proj1 (StqProtocol.fetch _ _ _ _ L A)) X) as Y. fold st in Y.
  destruct (CsrIrq.taken prev) eqn:D.
  - exact (proj2 (Interrupt.quiet _ _ _ _ L A (conj D (eq_trans (eq_sym (proj1 C)) D)))).
  - unfold LdEnable.trap in T. rewrite D,(proj2 C D) in T.
    assert (N : word st 99521 <> 0) by (change (flag st 99521 = true) in T;unfold flag in T;apply Z.eqb_eq in T;lia).
    pose proof (proj1 (NpcEvent.trap_dispatch _ _ _ _ L (CsrIrq.event _ _ _ _ L C) (or_intror N))) as Z.
    fold prev in Z. unfold StoreBus.contract,StqTrace.active,Stq.flush.
    assert (Q : flag prev 89879 = true) by (unfold flag;rewrite Z;reflexivity).
    rewrite Q,Y,andb_false_r. split; [reflexivity|discriminate].
Qed.
Definition stores_ok snapshots j i :=
  let prev := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let q := qid prev i in let w := bits (raw_key st i) in
  committing prev i = stores (raw_key st i) /\
  (stores (raw_key st i) = true ->
   permitted prev i = true /\
   replayed snapshots j q 12 32 pa_in = LoadAddress.address st /\
   HumaStore.width (replayed snapshots j q 6 2 func_in) = w /\
   replayed snapshots j q 2 32 data_in mod 2^w = source st i rs2_data mod 2^w).
Definition writeback snapshots j i :=
  RobWrite.contract (fst (snapshots j)) (fst (snapshots (S j))) i \/
  HumaDutGprData.GprData.separate snapshots j i.
Definition contract snapshots j i :=
  let prev := fst (snapshots j) in let st := fst (snapshots (S j)) in
  PhysicalChecker.matching prev st i /\ WalkTrace.contract st i /\ FenceTrace.contract st i /\
  CsrPrecise.contract prev st i /\ NpcFetch.paths prev st i /\ writeback snapshots j i /\
  (LdEnable.trap prev = false -> LdStep.normal prev st i) /\ (LdEnable.trap prev = false -> stores_ok snapshots j i).
Lemma store start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  PhysicalGuard.active st -> PhysicalChecker.matching prev st i ->
  CsrIrq.arbitration prev st ->
  (LdEnable.trap prev = false -> stores_ok snapshots j i) -> StoreBus.contract prev st i.
Proof.
  intros L st prev i A M C U. destruct (LdEnable.trap prev) eqn:D.
  - exact (trap_store _ _ _ _ L A C D).
  - pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
    pose proof (store_fire _ _ _ _ L A C) as J. fold st prev i in J.
    rewrite D,andb_true_r in J.
    assert (R : ReadTrace.matching st i).
    { intros _ B. unfold st,i. rewrite (Capture.previous _ _ _ _ _ _ _ L instruction_ff),
        (FetchLine.previous _ _ _ _ _ L I). exact (M (or_intror B)). }
    apply (StqProtocol.bridge _ _ _ _ L A). destruct (U eq_refl) as [X Y].
    split;[exact (eq_trans X (eq_sym J))|]. intro F.
    pose proof (Rs2.on_trace _ _ _ _ L A R (eq_trans (proj1 (StqProtocol.fetch _ _ _ _ L A)) F)) as V.
    destruct (Y (eq_trans (eq_sym J) F)) as (G & H & B & T). split;[exact G|]. split;[exact H|]. split;[exact B|].
    eapply eq_trans;[exact T|]. apply f_equal2;[exact (eq_sym V)|reflexivity].
Qed.
Theorem step start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  (Priority.event (env j) (env (S j)) prev i -> contract snapshots j i) ->
  PhysicalChecker.checked st.
Proof.
  intros L st prev i Q. apply (PhysicalChecker.assemble _ _ _ _ L). intro E.
  destruct (Q E) as (M & W & F & C & N & G & D & U).
  refine (conj M (conj W (conj F _))). intros n R.
  pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as A.
  assert (P : In n [17;19;20]%nat \/ Priority.priority n)
    by (unfold Priority.priority;cbn;lia).
  destruct P as [P|[P|[->|[P|P]]]].
  - refine (LoadHistory.trace _ _ _ _ L _ n P). intro B.
    destruct (LoadTrace.columns st i (proj1 (Slots.on_trace _ _ _ _ L))) as [X [Y Z]].
    change (LoadHistory.history_ok st i). unfold LoadHistory.history_ok.
    rewrite <- X, <- Y, <- Z, (previous _ _ _ _ _ _ _ L ld_en_ff),
      (previous _ _ _ _ _ _ _ L ld_addr_ff), (previous _ _ _ _ _ _ _ L ld_width_ff).
    exact (LdRefine.on_trace _ _ _ _ L E (proj1 C) D).
  - exact (StoreBus.step _ _ _ _ L A (store _ _ _ _ L A M (proj1 C) U) n P).
  - apply (PhysicalPc.on_trace _ _ _ _ L). intro B. unfold PhysicalPc.result.
    rewrite (previous _ _ _ _ _ _ _ L pc_ff),(previous _ _ _ _ _ _ _ L nextpc_ff).
    exact (NpcFetch.flow _ _ _ _ L E (CsrIrq.event _ _ _ _ L (proj1 C)) N).
  - exact (CsrPrecise.trace _ _ _ _ L (fun _ => C) n P).
  - destruct G as [G|G];[|exact (HumaDutGprData.GprData.writeback _ _ _ _ L G n P)].
    exact (Interrupt.writes _ _ _ _ L E (WritePath.reduce _ _ _ _ L E M
      (RobWrite.writeback _ _ _ _ L E (proj1 C) G)) n P).
Qed.
Theorem on_trace start env snapshots k :
  DutTrace.legal start env snapshots k ->
  (forall j, S j = k ->
    let prev := fst (snapshots j) in let i := Slots.slot (env k) in
    Priority.event (env j) (env k) prev i -> contract snapshots j i) ->
  PhysicalChecker.checked (fst (snapshots k)).
Proof.
  intros L F. destruct k as [|j].
  - exact (Retire.initial_idle _ _ _ _ L).
  - exact (step _ _ _ _ L (F j eq_refl)).
Qed.
End Upstream.

