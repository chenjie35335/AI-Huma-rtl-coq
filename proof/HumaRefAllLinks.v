From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaGuard HumaWireFrame HumaWires HumaWireEval HumaSweep HumaSettled HumaPorts HumaAllWires.
Import ListNotations.
#[local] Existing Instance HumaWireFrame.native_vids.
#[local] Existing Instance HumaWireFrame.native_vidops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Opaque generated_decls observer_decls checker_bound internal_start.
(* Every named RiscvTrans port, including both page-table walking interfaces,
   is observed at the same fixed point as its parent-side checker net. *)
From Huma Require Import HumaRefOutputs HumaRead HumaRefShape.
From Huma Require HumaRefInputLinks HumaRefLinks HumaRefFields HumaRefDecl.
Definition recognized (p : nat * nat) :=
  HumaRefInputLinks.input_link (fst p) (snd p) ||
  HumaRefLinks.output_link (fst p) (snd p).
Lemma links_recognized : forallb recognized (bindings connections_1077) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma links_ordered :
  consecutive 0 ports_n (map fst (bindings connections_1077)) = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque bindings connections_1077 ports_n.
Theorem sample_connection children inputs regs s j k :
  generated_sample children inputs regs s ->
  In (j,k) (bindings connections_1077) ->
  HumaRefFields.sample_pin s j = pin s k.
Proof.
  intros Run I. pose proof (proj1 (forallb_forall _ _) links_recognized _ I) as R.
  destruct (proj1 (orb_true_iff _ _) R) as [A|B].
  - exact (HumaRefInputLinks.sample_input children inputs regs s Run j k A).
  - exact (eq_sym (HumaRefLinks.sample_output children inputs regs s Run j k B)).
Qed.
Theorem all_reference_ports children inputs regs s :
  generated_sample children inputs regs s ->
  forall j, j < ports_n -> exists k,
  In (j,k) (bindings connections_1077) /\ HumaRefFields.sample_pin s j = pin s k.
Proof.
  intros Run j J. assert (M : In j (map fst (bindings connections_1077))).
  { rewrite (proj2 (HumaRefDecl.consecutive_spec _ _ _ links_ordered)), in_seq. lia. }
  destruct (proj1 (in_map_iff fst _ j) M) as [[x k] [E I]].
  cbn [fst] in E. subst x. exists k. split; [exact I|].
  exact (sample_connection _ _ _ _ _ _ Run I).
Qed.
Print Assumptions all_reference_ports.
