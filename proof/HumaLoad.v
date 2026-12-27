(* Local memory-report equations for verification/rtl/huma_load.svh.
   This separates lane positioning and history from the remaining
   obligations that the generated circuit realizes these equations and
   that its selected forwarding store is the architecturally latest one. *)
From Coq Require Import NArith List Bool Lia.
From Huma Require Import LatestVisibleWrite.
Import ListNotations.
Open Scope N_scope.

Module LoadMonitor.

(* Analogues of reference_load_shift and reference_load_remove_mask in
   processor-isa-proof/ReferenceWordSemantics, for N-valued reports. *)
Definition offset (a : N) := 8 * (a mod 4).
Definition read (word addr width : N) :=
  N.land (N.shiftr word (offset addr)) (N.ones width).
Definition place (data addr : N) :=
  N.shiftl data (offset addr) mod 2^32.

Lemma read_placed data addr width :
  offset addr + width <= 32 ->
  read (place data addr) addr width = data mod 2^width.
Proof.
  intro Fit. unfold read, place. rewrite N.land_ones.
  apply N.bits_inj. intro bit.
  destruct (N.lt_ge_cases bit width) as [Low | High].
  - rewrite !N.mod_pow2_bits_low by lia.
    rewrite N.shiftr_spec, N.mod_pow2_bits_low, N.shiftl_spec_high by lia.
    now rewrite N.add_sub.
  - now rewrite !N.mod_pow2_bits_high by lia.
Qed.

Definition aligned (addr width : N) :=
  width = 8 \/ (width = 16 /\ addr mod 2 = 0) \/
  (width = 32 /\ addr mod 4 = 0).

Lemma aligned_fits addr width :
  aligned addr width -> offset addr + width <= 32.
Proof.
  unfold aligned, offset. intros [-> | [[-> Even] | [-> Word]]].
  - pose proof (N.mod_lt addr 4 ltac:(lia)). lia.
  - pose proof (N.mod_lt addr 4 ltac:(lia)).
    pose proof (N.div_mod addr 4 ltac:(lia)).
    pose proof (N.div_mod addr 2 ltac:(lia)). lia.
  - rewrite Word. reflexivity.
Qed.

(* In an aligned store containing the load, off is the byte distance
   computed by lp_l2 or lp_wk before extracting or extending the result. *)
Theorem read_forwarded data off va pa width :
  va mod 4 = pa mod 4 ->
  aligned va width ->
  read (place (N.shiftr data (8 * off)) va) pa width =
    N.shiftr data (8 * off) mod 2^width.
Proof.
  intros Same Fit. unfold read at 1.
  replace (offset pa) with (offset va) by (unfold offset; now rewrite Same).
  apply read_placed. now apply aligned_fits.
Qed.

Corollary read_mmio data va pa width :
  va mod 4 = pa mod 4 ->
  aligned va width ->
  read (place data va) pa width = data mod 2^width.
Proof.
  intros Same Fit. exact (read_forwarded data 0 va pa width Same Fit).
Qed.

(* Newest cycle first. Reset, flush, or dispatch at this index take
   priority even when the ROB wrap flag has not changed. *)
Record report := {
  flag : bool;
  seen : bool;
  virtual : N;
  physical : N;
  data : N;
  width : N
}.

Record cycle := {
  clear : bool;
  wb_valid : bool;
  ld_v : bool;
  deferred : bool;
  sample : report
}.

Definition port c : option (option report) :=
  if clear c then Some None
  else if wb_valid c && ld_v c && negb (deferred c)
       then Some (Some (sample c)) else None.
Definition history := latest port (fun x => x) None.
Definition ready f r :=
  match r with
  | Some x => seen x && Bool.eqb f (flag x)
  | None => false
  end.

Lemma deferred_holds c past :
  clear c = false -> deferred c = true ->
  history (c :: past) = history past.
Proof.
  intros C D. unfold history. cbn [latest]. unfold port. rewrite C, D, andb_false_r. reflexivity.
Qed.

Theorem reuse_invalidates newer c older f :
  Forall (fun n => port n = None) newer ->
  clear c = true ->
  ready f (history (newer ++ c :: older)) = false.
Proof.
  intros Quiet Clear. unfold history. rewrite latest_skip by exact Quiet.
  cbn [latest]. unfold port. now rewrite Clear.
Qed.

Theorem load_at_retirement newer c older :
  Forall (fun n => port n = None) newer ->
  clear c = false -> wb_valid c = true -> ld_v c = true -> deferred c = false ->
  seen (sample c) = true ->
  let r := history (newer ++ c :: older) in
  r = Some (sample c) /\
  ready (flag (sample c)) r = true /\
  ready (negb (flag (sample c))) r = false.
Proof.
  intros Quiet C V L D S. unfold history. rewrite latest_skip by exact Quiet.
  cbn [latest]. unfold port. rewrite C,V,L,D. cbn [andb negb ready].
  rewrite S. destruct (flag (sample c)); repeat split.
Qed.

End LoadMonitor.
Print Assumptions LoadMonitor.read_forwarded.
Print Assumptions LoadMonitor.load_at_retirement.
