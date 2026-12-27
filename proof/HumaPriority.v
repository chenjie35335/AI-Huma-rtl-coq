(* Individual endpoints need neither translation-walk proofs nor proof of
   unrelated assertion success. All use the original generated monitor. *)
From Coq Require Import List Arith Lia.
From Pfv Require Import Lib.Lib Lang.Semantics.
From Huma Require Import HumaGuard HumaSelectedChecker HumaChecker
  HumaReadPins HumaStoreChecker HumaCsrBank HumaPcChecker.
From Huma Require HumaLaneSettled.
Local Open Scope nat_scope.
Local Opaque observe_446 observer_decls generated_decls.
#[local] Existing Instance HumaGuard.native_vids.
Section Lane.
Context (children : Children) (inputs regs : Semantics.State) (s : Sample)
  (Run : generated_sample children inputs regs s).

Theorem store_assertions :
  store_contract s -> property_18 s /\ property_21 s /\ property_22 s /\ property_23 s.
Proof.
  intro St. destruct (store_guarded s St) as [A [B [C D]]].
  pose proof (fun i => selected_sample_bridge children inputs regs s i Run) as P.
  exact (conj (P 18 ltac:(lia) A) (conj (P 21 ltac:(lia) B)
    (conj (P 22 ltac:(lia) C) (P 23 ltac:(lia) D)))).
Qed.

Theorem npc_assertion : npc_contract s -> property_24 s.
Proof.
  intro P. exact (selected_sample_bridge _ _ _ _ 24 Run ltac:(lia) (npc_from_contract s P)).
Qed.

Theorem privilege_assertions :
  csr_contract s -> forall i, 25 <= i < 62 -> passed_at s (first_slot + i).
Proof.
  intros C i H. exact (selected_sample_bridge _ _ _ _ i Run ltac:(lia) (csr_guards s i C H)).
Qed.

Theorem operand_assertions :
  source_contract s -> property_62 s /\ property_63 s /\
    property_64 s /\ property_65 s /\ property_66 s.
Proof.
  intro D. pose proof (HumaLaneSettled.sample_source_settled _ _ _ _ Run) as W. pose proof (fun i (H : 62 <= i <= 66) =>
    selected_sample_bridge children inputs regs s i Run ltac:(lia) (source_guards s i W D H)) as P.
  exact (conj (P 62 ltac:(lia)) (conj (P 63 ltac:(lia))
    (conj (P 64 ltac:(lia)) (conj (P 65 ltac:(lia)) (P 66 ltac:(lia)))))).
Qed.
End Lane.
