(* Joining the classification and permission observations only. This assumes
   a single PTE value, without presuming a memory or walk-response history. *)
From Coq Require Import ZArith Lia.
From Pfv Require Import Lib.Lib Lang.Semantics.
From HumaPtw Require Import Verification.
From Huma Require Import HumaPtw.
From Huma Require HumaPtwAccess.
Module PA := HumaPtwAccess.
Open Scope Z_scope.

Theorem sv32_leaf_permissions z top op mode s m :
  0 <= z < 2^30 ->
  sv32_kind z top = Leaf ->
  exists snap,
    generated_cycle (stim z top) HMapEmpty snap /\
    pins snap Leaf (z / 2^10) (z mod 2^8) /\
    PA.access_event (z mod 2^8) op mode s m (PA.permitted z op mode s m).
Proof.
  intros Hz Hleaf.
  assert (validptr: dut_kind z top = Table -> pointer_reserved z = false).
  { intro H. rewrite pointer_gap, H in Hleaf. destruct (pointer_reserved z); discriminate. }
  exists (solution z top).
  assert (Hcycle: generated_cycle (stim z top) HMapEmpty (solution z top)).
  { apply pte_cycle_exact; [lia|reflexivity]. }
  split; [exact Hcycle|]. split.
  - rewrite <- Hleaf. now apply sv32_pte_refinement.
  - replace (PA.permitted z op mode s m) with (PA.permitted (z mod 2^8) op mode s m).
    + apply PA.sv32_permission_refinement. apply Z.mod_pos_bound. lia.
    + unfold PA.permitted. repeat rewrite Z.mod_pow2_bits_low by lia. reflexivity.
Qed.
