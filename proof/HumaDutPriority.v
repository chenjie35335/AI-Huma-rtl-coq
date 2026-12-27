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
Import Bus Capture.
Module Priority.
Definition writes prev st i :=
  let dst := prior prev i rd_addr rd_addr_in in
  let data := source st i rd_data in
  forall w trap addr result,
  prior prev i wen wen_in = Z.b2z w ->
  DutTrace.signal st 100663 1 (Z.b2z trap) ->
  DutTrace.signal st 100712 5 addr ->
  DutTrace.signal st 99998 63 result ->
  WB.destination w dst = WB.destination (negb trap) addr /\
  (WB.destination (negb trap) addr <> 0 ->
    data = result mod 2^32 /\ DutTrace.signal st (WbSelect.next_id addr) 32 data).

Inductive stores (prev st:State) (i:nat) : Prop :=
| Write wb p earlier q r flag newer ds older data rs2 f pa :
    prefix_ok wb p earlier = true ->
    q = cursor p earlier -> wb q = true ->
    replay 0 (data_step q r flag) (newer ++ ds :: older) data ->
    Forall (fun cycle => sd_port q r flag cycle = None) newer ->
    sd_port q r flag ds = Some rs2 ->
    aligned f (pa mod 4) ->
    prior prev i st_en st_en_in =
      Z.b2z (store_valid wb p earlier (Lane true 6 0 q) false false false false) ->
    DutTrace.signal st 100103 1 1 ->
    prior prev i st_width st_width_in = HumaStore.width f ->
    StoreTrace.low_signal st 100016 7 6 (8 * 2^f) ->
    prior prev i st_addr st_addr_in = pa -> DutTrace.signal st 100104 32 pa ->
    prior prev i st_data st_data_in = data ->
    StoreTrace.low_signal st 100014 64 32 (Z.land rs2 (spec_mask (8 * 2^f))) ->
    stores prev st i
| NoWrite wb p earlier l flush sup sc pass :
    (flush = true \/ is_store l = false) ->
    prior prev i st_en st_en_in = Z.b2z (store_valid wb p earlier l flush sup sc pass) ->
    DutTrace.signal st 100103 1 0 ->
    stores prev st i.

Section Step.
Variables (start : State) (env : nat -> State) (snapshots : nat -> State * State) (j : nat).
Hypothesis L : DutTrace.legal start env snapshots (S j).
Let st := fst (snapshots (S j)).
Let prev := fst (snapshots j).
Let i := Slots.slot (env (S j)).
Lemma capture c ts : certified c -> checked c ts -> selected st i c /\
  DutTrace.signal st (out_id c) (Bus.width c) (prior prev i c ts).
Proof.
  intros C T. pose proof (proj2 (Slots.on_trace _ _ _ _ L) c C) as U.
  split;[exact U|]. unfold selected in U. rewrite (previous _ _ _ _ _ _ _ L T) in U. exact U.
Qed.
Lemma writeback : writes prev st i -> WB.sources st.
Proof.
  intros W w a data trap addr result E A D T X Y.
  rewrite (Retire.unique _ _ _ _ _ A (proj2 (capture _ _ rd_addr_checked rd_addr_ff))),
    (Retire.unique _ _ _ _ _ D (proj2 (Slots.on_trace _ _ _ _ L) _ rd_data_checked)).
  exact (W w trap addr result
    (Retire.unique _ _ _ _ _ (proj2 (capture _ _ wen_checked wen_ff)) E) T X Y).
Qed.
Lemma memory : stores prev st i -> StoreTrace.sources st.
Proof.
  pose proof (proj2 (capture _ _ st_en_checked st_en_ff)) as E.
  pose proof (proj2 (capture _ _ st_addr_checked st_addr_ff)) as A.
  pose proof (proj2 (capture _ _ st_data_checked st_data_ff)) as D.
  pose proof (proj2 (capture _ _ st_width_checked st_width_ff)) as W.
  intros [wb p earlier q r flag newer ds older data rs2 f pa P Q R S U V B En F Wid G Addr J Dat K
         |wb p earlier l flush sup sc pass Off En F].
  - rewrite En in E. rewrite Addr in A. rewrite Dat in D. rewrite Wid in W.
    exact (StoreTrace.Write st _ _ _ _ _ _ _ _ _ _ _ _ _ P Q R S U V B E F W G A J D K).
  - rewrite En in E. exact (StoreTrace.NoWrite st _ _ _ _ _ _ _ _ Off E F).
Qed.
End Step.
Definition flow prev st i :=
  let p := prior prev i pc pc_in in
  prior prev i nextpc nextpc_in =
  PhysicalPc.branch (word st 208728) (word st 224391)
    (PhysicalPc.branch (word st 99521) (PhysicalPc.base (word st 99489))
      (PhysicalPc.branch (word st 209125)
        (PhysicalPc.branch (word st 98991) (word st 74271) ((p+4) mod 2^32)) p)).
Definition event before after prev i :=
  DutTrace.signal after reset_n_id 1 1 /\ DutTrace.signal before reset_n_id 1 1 /\
  EdgeRetire.rob_valid prev i = 1.
Definition contract prev st i :=
  writes prev st i /\ stores prev st i /\ flow prev st i /\ PhysicalCsr.contract st i.
Definition priority (n:nat) :=
  In n [18;21;22;23]%nat \/ n = 24%nat \/ (25<=n<=61)%nat \/ (67<=n<=70)%nat.
Theorem step start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  (event (env j) (env (S j)) prev i -> contract prev st i) ->
  forall n, priority n -> PhysicalEvent.passes st n.
Proof.
  intros L st prev i Q n R.
  assert (F : PhysicalGuard.active st -> contract prev st i)
    by exact (fun A => Q (proj1 (EdgeRetire.active_iff _ _ _ _ L) A)).
  destruct R as [S0|[->|[C|W]]].
  - exact (StoreTrace.on_trace _ _ _ _ L (fun A => memory _ _ _ _ L (proj1 (proj2 (F A)))) n S0).
  - apply (PhysicalPc.on_trace _ _ _ _ L). intro A. unfold PhysicalPc.result.
    rewrite (previous _ _ _ _ _ _ _ L pc_ff),(previous _ _ _ _ _ _ _ L nextpc_ff).
    exact (proj1 (proj2 (proj2 (F A)))).
  - exact (PhysicalCsr.trace _ _ _ _ L (fun A => proj2 (proj2 (proj2 (F A)))) n C).
  - exact (WB.on_trace _ _ _ _ L (fun A => writeback _ _ _ _ L (proj1 (F A))) n W).
Qed.
Theorem on_trace start env snapshots k :
  DutTrace.legal start env snapshots k ->
  (forall j, S j = k ->
    let prev := fst (snapshots j) in let i := Slots.slot (env k) in
    event (env j) (env k) prev i -> contract prev (fst (snapshots k)) i) ->
  forall n, priority n -> PhysicalEvent.passes (fst (snapshots k)) n.
Proof.
  intros L F n R. destruct k as [|j].
  - pose proof (Retire.initial_idle _ _ _ _ L) as Z.
    apply Forall_forall. intros p P. apply (proj1 (Forall_forall _ _) Z).
    apply in_concat. exists (nth n checker_ports []). split;[|exact P].
    apply nth_In. change (n<71)%nat. unfold priority in R. cbn in R. lia.
  - exact (step _ _ _ _ L (F j eq_refl) n R).
Qed.
End Priority.
Print Assumptions Priority.on_trace.
