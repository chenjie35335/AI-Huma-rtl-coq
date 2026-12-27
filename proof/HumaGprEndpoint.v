(* Four concrete writeback assertions. The independent selected-observer
   bridge allows their use before unrelated checker obligations are closed. *)
From Coq Require Import List ZArith PeanoNat Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaGuard HumaSelectedChecker HumaGpr HumaGprChecker.
From Huma Require HumaSettled.
Import CheckerWithAction_Circuit.
Local Open Scope nat_scope.
Local Opaque wfind observer_decls observe_446.
#[local] Existing Instance HumaGuard.native_vids.
#[local] Existing Instance HumaGuard.native_vidops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.

Definition writeback_assertions (s : Sample) :=
  property_67 s /\ property_68 s /\ property_69 s /\ property_70 s.

Section Sampled.
Context (children : Children) (inputs registers : Semantics.State) (s : Sample).
Hypothesis SampleOK : generated_sample children inputs registers s.
Let Settled : wb_settled s := HumaSettled.sample_wb_settled _ _ _ _ SampleOK.

Lemma selected_writeback :
  (forall i, 67 <= i <= 70 -> HumaGuarded s i) -> writeback_assertions s.
Proof.
  intro G.
  pose proof (fun i (H : 67 <= i <= 70) => selected_sample_bridge children inputs registers s i SampleOK
              ltac:(lia) (G i H)) as P.
  exact (conj (P 67 ltac:(lia)) (conj (P 68 ltac:(lia))
      (conj (P 69 ltac:(lia)) (P 70 ltac:(lia))))).
Qed.

Theorem writeback_refinement :
  wb_contract s -> writeback_assertions s.
Proof.
  intro C. apply selected_writeback. intros i. exact (wb_guards s i Settled C).
Qed.

Context (addr : nat) (fault live running irq : bool) (sl : slot).
Hypotheses (Range : addr < 32)
  (Address : wb_pin s w_specCore_io_commit_rdAddr = word (Z.of_nat addr) 5)
  (Exception : wb_pin s w_specCore_io_commit_exception = flag fault)
  (Live : wb_pin s w_io_instCommit_valid = flag live)
  (Running : wb_pin s w__checkInst_T_4 = flag running)
  (Wen : wb_pin s w_io_writeback_rdWen = flag (monitor_we irq sl))
  (DutA : wb_pin s w_io_writeback_rdAddr = word (Z.of_N (dut_addr sl)) 5).

Theorem trap_writeback :
  (irq = true \/ pf_inst sl = true \/ pf_load sl = true \/
   pf_store sl = true \/ illegal sl = true \/ inst_type sl = 9%N) ->
  fault = true -> writeback_assertions s.
Proof.
  intros D F. apply selected_writeback. intros i.
  exact (trap_guards s Settled addr Range Address fault Exception live running Live Running
      irq sl Wen DutA i D F).
Qed.

Theorem nonwriter_writeback :
  (dest_en sl = false \/ areg sl = 0%N \/ (32 <= areg sl)%N) ->
  addr = 0 -> writeback_assertions s.
Proof.
  intros D A. apply selected_writeback. intros i.
  apply (nonwriter_guards s Settled addr Range Address fault Exception live running Live Running
      irq sl Wen DutA i).
  - unfold monitor_we, reclaim. destruct D as [->|[->|H]].
    + now rewrite !Bool.andb_false_r.
    + now rewrite !Bool.andb_false_r.
    + rewrite (proj2 (N.ltb_ge _ _) H). now rewrite Bool.andb_false_r.
  - unfold writes. rewrite A. destruct fault; reflexivity.
Qed.
End Sampled.
Print Assumptions writeback_refinement.
Print Assumptions trap_writeback.
