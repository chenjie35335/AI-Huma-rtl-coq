(* Local write/lookup contracts for the history in huma_walk{,_fetch}.svh.
   The ITLB and DTLB have the same replacement and tag-match rules. The
   caller supplies the actual sequence of accepted responses and slot
   writes and establishes that the selected tuple reaches retirement. *)
From Coq Require Import List ZArith Bool Lia.
From Huma Require Import HumaGuard HumaRead HumaChecker HumaSelectedChecker HumaWalkChecker.
Local Open Scope Z_scope.

Module WalkHistory.
Record Tag := {
  vpn : Z;
  asid : Z;
  global : bool;
  megapage : bool
}.
Record Trace := {
  root : Z;
  page : Z;
  pte : Z
}.

(* A table entry can only be written by a usable, non-faulting refill.
   A first-level pointer cannot have produced a megapage refill. *)
Definition linked (tag : Tag) (r : Trace) :=
  page r = vpn tag /\
  (dut_descend (pte r) = true -> megapage tag = false).
Record Bank := {
  live : nat -> bool;
  tags : nat -> Tag;
  history : nat -> Trace
}.
Definition invariant (b : Bank) :=
  forall j, live b j = true -> linked (tags b j) (history b j).
Inductive Update :=
| Clear
| Hold
| Fill (slot : nat) (tag : Tag) (response : Trace).
Definition allowed u :=
  match u with Fill _ t r => linked t r | _ => True end.
Definition replace {A} (old : nat -> A) j a :=
  fun i => if Nat.eqb i j then a else old i.
Definition step b u :=
  match u with
  | Clear => Build_Bank (fun _ => false) (tags b) (history b)
  | Hold => b
  | Fill j t r => Build_Bank (replace (live b) j true)
                             (replace (tags b) j t) (replace (history b) j r)
  end.

(* Clear represents reset or SFENCE even if refill_valid is high. In
   contrast, a cancelled walk can retire an early refill. Use Fill when
   u_store.write_en, without excluding ordinary pipeline redirects. *)
Lemma step_preserves b u :
  invariant b -> allowed u -> invariant (step b u).
Proof.
  intros H W. destruct u as [| |j tag r].
  - intros i G. discriminate.
  - exact H.
  - intros i. cbn [step live tags history replace]. unfold replace.
    destruct (Nat.eqb i j); [intros _; exact W|apply H].
Qed.
Theorem replay b us :
  (forall i, live b i = false) -> Forall allowed us ->
  invariant (fold_left step us b).
Proof.
  intros Init Events.
  assert (Inv : invariant b).
  { intros i L. rewrite Init in L. discriminate. }
  clear Init. induction Events in b, Inv |- *.
  - exact Inv.
  - cbn [fold_left]. apply IHEvents. now apply step_preserves.
Qed.

Definition tag_match t address csr :=
  (global t = true \/ asid t = csr / 2^22 mod 512) /\
  vpn t / 1024 = address / 2^22 /\
  (megapage t = false -> vpn t mod 1024 = address / 4096 mod 1024).
Definition at_query address csr r :=
  Build_Translation true address csr (root r) (page r) (pte r).
Lemma hit_record tag r address csr :
  linked tag r -> tag_match tag address csr ->
  root r = csr mod 2^20 -> same_mapping (at_query address csr r).
Proof.
  intros [P M] [_ [U L]] Root _.
  cbn [at_query witness_root witness_vpn raw_l1 satp va]. rewrite P.
  split; [exact Root|]. split; [exact U|]. intro T. now apply L, M.
Qed.

(* A hit is selected at translation time, before any later eviction.
   No no-duplicate invariant is needed. A side condition remains for
   retaining a global entry across SATP root changes: ASID matching
   alone does not imply agreement of the physical root address. *)
Inductive origin : Translation -> Prop :=
| Disabled t : requested t = false -> origin t
| Bypass address csr r :
    page r = address / 4096 ->
    root r = csr mod 2^20 ->
    origin (at_query address csr r)
| Forward address csr tag r :
    linked tag r -> tag_match tag address csr ->
    root r = csr mod 2^20 ->
    origin (at_query address csr r)
| Cached b updates slot address csr :
    (forall j, live b j = false) -> Forall allowed updates ->
    let final := fold_left step updates b in
    live final slot = true ->
    tag_match (tags final slot) address csr ->
    root (history final slot) = csr mod 2^20 ->
    origin (at_query address csr (history final slot)).

Theorem selected_mapping t : origin t -> same_mapping t.
Proof.
  intro W. destruct W as [t Off|a c r P R|a c tag r Link Hit R|b us j a c Init Events final Live Hit R].
  - intro Active. congruence.
  - intros _. cbn [at_query witness_root witness_vpn satp va]. rewrite P.
    split; [exact R|]. split; [rewrite Z.div_div by lia|intros _]; reflexivity.
  - exact (hit_record tag r a c Link Hit R).
  - exact (hit_record _ _ _ _ (replay b us Init Events j Live) Hit R).
Qed.

Definition aligned s :=
  exists d i valid rst,
    pin s w_io_instCommit_valid = flag valid /\ pin s w_reset = flag rst /\
    origin d /\ origin i /\
    walk_pins s d1 d true /\ walk_pins s d0 d false /\
    walk_pins s i1 i true /\ walk_pins s i0 i false.

Lemma aligned_contract s : aligned s -> walk_contract s.
Proof.
  intros (d & i & valid & rst & V & R & D & I & Pins).
  exists d, i, valid, rst. split; [exact V|]. split; [exact R|].
  split; [now apply selected_mapping|]. split; [now apply selected_mapping|exact Pins].
Qed.

Theorem walk_passes children inputs registers s n :
  generated_sample children inputs registers s -> walk_settled s ->
  aligned s -> (2 <= n <= 9)%nat -> passed_at s (first_slot + n).
Proof.
  intros Sample Stable History Range.
  apply (selected_sample_bridge _ _ _ _ _ Sample); [lia|].
  exact (walk_guarded _ _ Stable (aligned_contract s History) Range).
Qed.
End WalkHistory.
