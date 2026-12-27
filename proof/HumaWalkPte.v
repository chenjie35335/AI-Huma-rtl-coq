(* The two VerilRocq models use distinct types of identifiers. Keep PTE
   observations local, then translate the bits to checker-level words. *)
From Coq Require Import ZArith Bool Lia.
From coqutil.Z Require Import BitOps.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaGuard HumaRead HumaChecker HumaSelectedChecker
  HumaWalkChecker HumaWalkHistory.
From HumaPtw Require Import Verification.
From Huma Require Import HumaPtw.
Local Open Scope Z_scope.

Lemma classifier_pointer raw :
  dut_kind raw true = Table <-> dut_descend raw = true.
Proof.
  unfold dut_kind, bad_pte, encoded, dut_descend.
  destruct (Z.testbit raw 0), (Z.testbit raw 1), (Z.testbit raw 2),
           (Z.testbit raw 3), (mismatch raw true); simpl; intuition discriminate.
Qed.

(* At the root event the walker decides to issue a second read iff the
   generated classifier raises pointer. The payload is exactly the low
   twenty bits of the PPN, including when the source has bit 30 or 31 set. *)
Theorem classifier_cycle raw snap :
  0 <= raw < 2^32 ->
  generated_cycle (stim raw true) HMapEmpty snap ->
  sfind SignalIds.pointer (fst snap) = Sret (HumaPtw.flag (dut_descend raw)) /\
  sfind SignalIds.ppn (fst snap) = Sret (vector (raw / 2^10 mod 2^20) 20).
Proof.
  intros R Cycle.
  destruct (pte_all_inputs raw true R) as [s [C Pins]].
  apply (pte_cycle_exact _ _ _ R) in Cycle, C. subst s snap.
  rewrite (bitSlice_alt raw 10 30) in Pins by lia.
  unfold bitSlice' in Pins. pose proof (classifier_pointer raw) as Kind.
  destruct (dut_kind raw true), (dut_descend raw); try solve [exfalso; clear - Kind; intuition discriminate].
  all: unfold pins in Pins; destruct Pins as (_ & Ptr & _ & Ppn & _); split; [exact Ptr|exact Ppn].
Qed.

(* The two observation obligations below split along the actual components:
   the reference emits requests and addresses, while the history retains
   the two bus grants and the result of the first classification. *)
Definition observed_trace s top_port bottom_port t :=
  requested t = true ->
  exists snap desc page,
    0 <= raw_l1 t < 2^32 /\
    generated_cycle (stim (raw_l1 t) true) HMapEmpty snap /\
    sfind SignalIds.pointer (fst snap) = Sret (HumaPtw.flag desc) /\
    sfind SignalIds.ppn (fst snap) = Sret (vector page 20) /\
    pin s (dut_ack top_port) = HumaRead.flag true /\
    pin s (dut_addr top_port) = HumaRead.bits 32
      ((witness_root t * 1024 + witness_vpn t / 1024) * 4) /\
    pin s (dut_ack bottom_port) = HumaRead.flag desc /\
    (desc = true -> pin s (dut_addr bottom_port) = HumaRead.bits 32
      ((page * 1024 + witness_vpn t mod 1024) * 4)).

Definition reference_query s p t top :=
  pin s (ref_req p) = HumaRead.flag (queried t top) /\
  (queried t top = true -> pin s (ref_addr p) = HumaRead.bits 32 (reference_addr t top)).

Lemma flag_eq (x y : bool) : HumaPtw.flag x = HumaPtw.flag y -> x = y.
Proof. destruct x, y; intro H; try reflexivity; discriminate H. Qed.

Theorem trace_pins s p q t :
  observed_trace s p q t ->
  reference_query s p t true -> reference_query s q t false ->
  walk_pins s p t true /\ walk_pins s q t false.
Proof.
  intros Obs [V1 A1] [V0 A0].
  split.
  - split; [exact V1|]. split; [|exact A1]. intro R.
    destruct (Obs R) as (snap & d & page & Size & C & P & B & V & A & _).
    unfold returned. rewrite R. split; [exact V|intros _; exact A].
  - split; [exact V0|]. split; [|exact A0]. intro R.
    destruct (Obs R) as (snap & d & page & Size & C & P & B & _ & _ & V & A).
    destruct (classifier_cycle _ _ Size C) as [Ptr Ppn].
    rewrite Ptr in P. rewrite Ppn in B. injection B as <-.
    assert (Desc : d = dut_descend (raw_l1 t)).
    { apply flag_eq. symmetry. exact (f_equal (fun a => match a with Sret b => b | _ => HMapEmpty end) P). }
    subst d. unfold returned. rewrite R. split; [exact V|exact A].
Qed.

Definition path_record s p q t :=
  WalkHistory.origin t /\ observed_trace s p q t /\
  reference_query s p t true /\ reference_query s q t false.

Theorem checked_walk children inputs registers s n d i valid rst :
  generated_sample children inputs registers s -> walk_settled s ->
  pin s w_io_instCommit_valid = HumaRead.flag valid ->
  pin s w_reset = HumaRead.flag rst ->
  path_record s d1 d0 d -> path_record s i1 i0 i ->
  (2 <= n <= 9)%nat -> passed_at s (first_slot + n).
Proof.
  intros S W V R [D [OD [D1 D0]]] [I [OI [I1 I0]]] Range.
  apply (WalkHistory.walk_passes _ _ _ _ _ S W); [|exact Range].
  exists d, i, valid, rst. split; [exact V|]. split; [exact R|].
  split; [exact D|]. split; [exact I|].
  destruct (trace_pins _ _ _ _ OD D1 D0) as [T B].
  split; [exact T|]. split; [exact B|exact (trace_pins _ _ _ _ OI I1 I0)].
Qed.
