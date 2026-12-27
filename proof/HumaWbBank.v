(* Reduce retirement to the concrete selected reference row. No axiom of
   choice for a bank of 32 words and no free reference pin bindings. *)
From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaGuard HumaIdle HumaGpr HumaGprChecker HumaGprEndpoint.
From Huma Require HumaRefFields HumaRefLinks HumaLaneSettled HumaFence.
Import ListNotations CheckerWithAction_Circuit.
#[local] Existing Instance HumaGuard.native_vids.
#[local] Existing Instance HumaGuard.native_vidops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Opaque wfind generated_decls observer_decls RiscvTrans_Verification.generated_decls.
Local Open Scope nat_scope.
Definition ref_row i := N.to_nat (308 + N.of_nat i)%N.
Definition value (s : Sample) k :=
  match HumaRefFields.sample_pin s k with
  | Sret v => zof (hbits v)
  | _ => 0%Z end.
Definition bank s i := value s (ref_row i).
Definition dest s := Z.to_nat (value s RiscvTrans_Circuit.w_io_commit_rdAddr).
Definition exception s := Z.eqb (value s RiscvTrans_Circuit.w_io_commit_exception) 1.
Definition result s := value s RiscvTrans_Circuit.w_io_commit_rdData.
Lemma bank_links i : i < 32 ->
  HumaRefFields.matching_width (ref_row i) 32 = true /\
  HumaRefLinks.output_link (ref_row i) (next_wire i) = true.
Proof.
  intro L. assert (Check : forallb (fun j =>
    HumaRefFields.matching_width (ref_row j) 32 &&
    HumaRefLinks.output_link (ref_row j) (next_wire j)) (seq 0 32) = true)
    by (vm_compute;reflexivity).
  exact (proj1 (andb_true_iff _ _) (proj1 (forallb_forall _ _) Check i
    ltac:(apply in_seq;lia))).
Qed.
Section Sampled.
Context (children : Children) (inputs regs : State) (s : Sample)
  (Run : generated_sample children inputs regs s).
Lemma typed_output j k w :
  HumaRefFields.matching_width j w = true ->
  HumaRefLinks.output_link j k = true ->
  (0 <= value s j < 2^w)%Z /\ wb_pin s k = word (value s j) w.
Proof.
  intros W L. destruct (HumaRefFields.pin_defined _ _ _ _ Run j w W) as [x [X E]].
  unfold value. rewrite E. split; [exact X|].
  exact (eq_trans (HumaRefLinks.sample_output _ _ _ _ Run j k L) E).
Qed.
Lemma typed_bank i : i < 32 -> wb_pin s (next_wire i) = word (bank s i) 32.
Proof.
  intro H. destruct (bank_links _ H) as [W L]. exact (proj2 (typed_output _ _ _ W L)).
Qed.
Lemma active_level : reporting s -> wb_pin s w__checkInst_T_4 = flag true.
Proof.
  intros [R _]. pose proof (HumaLaneSettled.sample_fence_settled _ _ _ _ Run 32 ltac:(lia)) as S.
  cbv [HumaFence.fence_settled HumaFence.fence_net items_8 sv_expr_id] in S.
  change (wb_pin s w__checkInst_T_4 =
    evalExpr observer_decls fmapEmpty [] (fst (sample_state s)) HMapEmpty
       (VExprUniOp VUniNeg (VExprId w_reset))) in S.
  rewrite S. cbn [evalExpr].
  change (wfind observer_decls [] (fst (sample_state s)) HMapEmpty w_reset = flag false) in R.
  now rewrite R.
Qed.

(* Only the row whose architectural destination is written matters. *)
Definition retirement :=
  exists irq sl pre post a older,
    wb_pin s w_io_writeback_rdWen = flag (monitor_we irq sl) /\
    wb_pin s w_io_writeback_rdAddr = word (Z.of_N (dut_addr sl)) 5 /\
    wb_pin s w_io_writeback_rdData = word (Z.of_N (dut_data sl post)) 32 /\
    destination_refines (dest s) (exception s) irq sl /\
    (writes (dest s) (exception s) = true ->
      Z.of_N (after irq pre post a (sl::older) (N.of_nat (dest s))) = bank s (dest s) /\
      result s = bank s (dest s)).
Lemma reporting_contract : reporting s -> retirement -> wb_contract s.
Proof.
  intros Live (irq & sl & pre & post & a & older & En & Addr & Data & D & V).
  destruct (typed_output RiscvTrans_Circuit.w_io_commit_rdAddr w_specCore_io_commit_rdAddr 5
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as [A IA].
  destruct (typed_output RiscvTrans_Circuit.w_io_commit_exception w_specCore_io_commit_exception 1
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as [F IF].
  destruct (typed_output RiscvTrans_Circuit.w_io_commit_rdData w_specCore_io_commit_rdData 32
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as [_ ID].
  exists (dest s), (bank s), (exception s), true, true, irq, sl, pre, post, a, older.
  split; [unfold dest;lia|]. split; [unfold dest; rewrite Z2Nat.id by lia; exact IA|].
  split; [exact typed_bank|]. split.
  { unfold exception. change (0 <= value s RiscvTrans_Circuit.w_io_commit_exception < 2)%Z in F.
    rewrite IF. destruct (Z.eqb_spec (value s RiscvTrans_Circuit.w_io_commit_exception) 1) as [->|N]; [reflexivity|].
    replace (value s RiscvTrans_Circuit.w_io_commit_exception) with 0%Z by lia. reflexivity. }
  split; [exact (proj2 Live)|]. split; [exact (active_level Live)|].
  split; [exact En|]. split; [exact Addr|]. split; [exact Data|].
  split; [exact (fun _ _ => D)|].
  assert (K : writing (dest s) (exception s) true true = true -> writes (dest s) (exception s) = true).
  { unfold writing. destruct (writes (dest s) (exception s)); easy. }
  split; intro W; destruct (V (K W)) as [Q B]; [exact Q|].
  exact (eq_trans ID (f_equal (fun x => word x 32) B)).
Qed.
Theorem reporting_writeback : reporting s -> retirement -> writeback_assertions s.
Proof. intros R H. exact (writeback_refinement _ _ _ _ Run (reporting_contract R H)). Qed.
End Sampled.
Print Assumptions reporting_writeback.
