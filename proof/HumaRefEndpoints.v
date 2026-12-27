(* The child evaluator from the same checker sample supplies every
   continuous assignment used by the PC, interrupt and load proofs. *)
From Coq Require Import List ZArith.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaCsrChecker HumaPcReference HumaLoadReference.
From Huma Require HumaRefLinks HumaRefSettled.
Require Import RiscvTrans_Circuit.
Import ListNotations.
#[local] Existing Instance HumaCsrChecker.vids.
#[local] Existing Instance HumaCsrChecker.vops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Opaque RiscvTrans_Verification.generated_decls wfind.
Module C := CheckerWithAction_Verification.
Section Endpoint.
Context (children : C.Children) (inputs regs : State) (s : C.Sample)
  (Run : C.generated_sample children inputs regs s).
Let d := RiscvTrans_Verification.generated_decls.
Let st := fst (RiscvTrans_Verification.sample_state (C.sample_child_1077 s)).
Let D := HumaRefSettled.checker_sample_decode _ _ _ _ Run.
Let rd := wfind d [] st HMapEmpty.
Let ev := evalExpr d fmapEmpty [] st HMapEmpty.
Lemma pc_rows chunk n x e : In chunk pc_chunks ->
  item_at n chunk = Some (net x e) -> rd x = ev e.
Proof.
  intros [<-|[<-|[<-|[<-|[]]]]].
  - exact (D 147%nat n x e).
  - exact (D 252%nat n x e).
  - exact (D 253%nat n x e).
  - exact (D 254%nat n x e).
Qed.
Lemma pc_link v :
  rd w_io_next_pc = bv 32 (Z.of_N v) -> HumaPcChecker.ref_pc s v.
Proof.
  intro E. apply (HumaPcChecker.pc_read C.observer_decls).
  exact (eq_trans (HumaRefLinks.sample_output _ _ _ _ Run w_io_next_pc
    C.w_specCore_io_next_pc ltac:(vm_compute;reflexivity)) E).
Qed.
Definition sample_pc :=
  checker_ref_pc d fmapEmpty [] st HMapEmpty pc_rows s pc_link.
Definition sample_irq :=
  irq_code_match d fmapEmpty [] st HMapEmpty (fun n x e _ => D 127%nat n x e).
Definition sample_load :=
  ReferenceLoad.integer_load_candidates d fmapEmpty [] st HMapEmpty
    (D 153%nat) (D 155%nat) (D 157%nat) (D 159%nat) (D 161%nat).
End Endpoint.
Print Assumptions sample_pc.
Print Assumptions sample_irq.
Print Assumptions sample_load.
