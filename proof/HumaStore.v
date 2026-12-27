(* RV32 staged LSU, b5a3b52. Local contracts over P1/P6 and lp_wbuf input
   projections. Connecting the records to the elaborated circuit and proving
   ROB/STQ and operand correspondence on reachable traces are separate goals. *)
From Coq Require Import Bool ZArith Lia List.
From Huma Require Import LatestVisibleWrite.
Import ListNotations.
Local Open Scope Z_scope.

(* lp_ptr.g_cm_par. Earlier includes all older ROB slots, even invalid ones.
   n_st counts attempted stores, not just accepted ones. *)
Record lane := Lane { retire : bool; kind : Z; amo : Z; idx : Z }.
Definition is_store l := retire l &&
  ((kind l =? 6) || ((kind l =? 18) && negb (amo l =? 2))).
Definition ptr (head committed : Z) := (head + committed) mod 64.
Definition next_ptr p l := if is_store l then (p + 1) mod 64 else p.
Fixpoint cursor p earlier :=
  match earlier with
  | [] => p
  | l :: rest => cursor (next_ptr p l) rest
  end.
Definition slot_ok (wb : Z -> bool) p l :=
  negb (is_store l) || (wb (idx l) && (idx l =? p)).
Fixpoint prefix_ok wb p earlier :=
  match earlier with
  | [] => true
  | l :: rest => slot_ok wb p l && prefix_ok wb (next_ptr p l) rest
  end.
Definition cm_match wb p earlier l :=
  is_store l && slot_ok wb (cursor p earlier) l && prefix_ok wb p earlier.
Definition store_valid wb p earlier l flush suppress lrsc pass :=
  cm_match wb p earlier l && negb flush && negb suppress && (negb lrsc || pass).

Lemma cursor_n_st h c earlier :
  cursor (ptr h c) earlier = ptr h (c + Z.of_nat (length (filter is_store earlier))).
Proof.
  revert c. induction earlier as [|l rest IH]; intro c.
  - cbn. now rewrite Z.add_0_r.
  - cbn [cursor filter]. unfold next_ptr. destruct (is_store l).
    + replace ((ptr h c + 1) mod 64) with (ptr h (c+1)).
      * rewrite IH. cbn [length]. rewrite Nat2Z.inj_succ. f_equal. lia.
      * unfold ptr. rewrite Z.add_mod_idemp_l by lia. f_equal. lia.
    + apply IH.
Qed.

Lemma store_enabled wb p earlier l flush suppress lrsc pass :
  store_valid wb p earlier l flush suppress lrsc pass = true <->
  is_store l = true /\ wb (idx l) = true /\ idx l = cursor p earlier /\
  prefix_ok wb p earlier = true /\ flush = false /\ suppress = false /\
  (lrsc = false \/ pass = true).
Proof.
  unfold store_valid, cm_match, slot_ok.
  rewrite !andb_true_iff, !orb_true_iff, !andb_true_iff, !negb_true_iff, Z.eqb_eq.
  destruct (is_store l); intuition congruence.
Qed.

(* A flush is shared by all lanes. In particular an interrupted incomplete
   store cannot write, regardless of the values in its STQ slot. *)
Lemma store_flush wb p earlier l sup sc pass :
  store_valid wb p earlier l true sup sc pass = false.
Proof. unfold store_valid. now rewrite andb_false_r. Qed.

(* P6: in a fixed allocation epoch of a fixed STQ entry, higher matching
   STD ports override lower ports. A new allocation starts data=0. *)
Record std := Std { sd_v : bool; sd_stq : Z; sd_rob : Z; sd_flag : bool; sd_data : Z }.
Definition sd_hit q r flag d :=
  sd_v d && (sd_stq d =? q) && (sd_rob d =? r) && Bool.eqb (sd_flag d) flag.
Definition select_data q r flag acc d :=
  if sd_hit q r flag d then Some (sd_data d) else acc.
Definition sd_port q r flag ds := fold_left (select_data q r flag) ds None.
Definition data_step q r flag ds (prev cur : Z) :=
  cur = match sd_port q r flag ds with Some v => v | None => prev end.

Lemma sd_priority q r flag ports d :
  sd_port q r flag (ports ++ [d]) =
  if sd_hit q r flag d then Some (sd_data d) else sd_port q r flag ports.
Proof. unfold sd_port. rewrite fold_left_app. reflexivity. Qed.

Lemma captured_operand q r flag newer ds older data rs2 :
  replay 0 (data_step q r flag) (newer ++ ds :: older) data ->
  Forall (fun cycle => sd_port q r flag cycle = None) newer ->
  sd_port q r flag ds = Some rs2 -> data = rs2.
Proof.
  intros Run Quiet Last.
  pose proof (replay_latest (sd_port q r flag) (@id Z) 0 (@id Z) 0
    (data_step q r flag) eq_refl (fun _ _ _ H => H) _ _ Run) as H.
  rewrite latest_skip in H by exact Quiet. cbn [latest] in H. now rewrite Last in H.
Qed.

(* lsu_pkg.mem_width, store_strb and align_store_data specialized to XLEN=32.
   The argument f is func3[1:0]. Full strobe is 5 bits. *)
Definition width f := 8 * (if f =? 0 then 1 else if f =? 1 then 2 else 4).
Definition strb f off :=
  if f =? 0 then Z.shiftl 1 off else
  if f =? 1 then Z.shiftl 3 off else if f =? 2 then 15 else 0.
Definition aligned_data f off data :=
  if f =? 0 then Z.shiftl (data mod 256) (8*off) mod 2^32 else
  if f =? 1 then Z.shiftl (data mod 65536) (8*off) mod 2^32 else
  if f =? 2 then data else 0.
Definition aligned f off :=
  (f = 0 /\ 0 <= off < 4) \/ (f = 1 /\ (off = 0 \/ off = 2)) \/ (f = 2 /\ off = 0).
Definition mask w :=
  if w =? 8 then 255 else if w =? 16 then 65535 else if w =? 32 then 4294967295 else 0.
(* CheckerWithAction.sv, _storeDataMask_T_1/3/5 and storeDataMask. *)
Definition spec_mask w :=
  if w =? 64 then 18446744073709551615 else
  if w =? 32 then 4294967295 else if w =? 16 then 65535 else if w =? 8 then 255 else 0.

Lemma aligned_lanes f off :
  aligned f off ->
  width f = 8 * 2^f /\ mask (width f) = spec_mask (width f) /\
  spec_mask (width f) = Z.ones (width f) /\
  strb f off = Z.shiftl (Z.ones (2^f)) off /\
  strb f off mod 16 = strb f off /\
  0 <= 8*off /\ 0 <= width f /\ 8*off + width f <= 32.
Proof.
  intros [[-> B]|[[-> [-> | ->]]|[-> ->]]].
   assert (off=0 \/ off=1 \/ off=2 \/ off=3) as [->|[->|[-> | ->]]] by lia.
  all: vm_compute; repeat split; congruence.
Qed.

(* Canonical ZArith lane cancellation from verilrocq-lab's NERV
   MemoryStoreLanes, applied to the truncated P6 operand. *)
Lemma low_store_bytes_survive_lane_shift data shift bits :
  0 <= shift -> 0 <= bits -> shift + bits <= 32 ->
  (Z.shiftr (Z.shiftl data shift mod 2 ^ 32) shift) mod 2 ^ bits = data mod 2 ^ bits.
Proof.
  intros Hshift Hwidth Hfit.
  rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  replace 32 with (32 - shift + shift) at 1 by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.mul_mod_distr_r by (apply Z.pow_nonzero; lia).
  rewrite Z.div_mul by (apply Z.pow_nonzero; lia).
  symmetry. apply Znumtheory.Zmod_div_mod; try (apply Z.pow_pos_nonneg; lia).
  exists (2 ^ (32 - shift - bits)).
  replace (32 - shift) with ((32 - shift - bits) + bits) at 1 by lia.
  now rewrite Z.pow_add_r by lia.
Qed.

Lemma aligned_readback f off data :
  aligned f off ->
  Z.shiftr (aligned_data f off data) (8*off) mod 2^(width f) =
  Z.land data (spec_mask (width f)).
Proof.
  intro A. destruct (aligned_lanes _ _ A) as [_ [_ [M [_ [_ [S [W Fit]]]]]]].
  rewrite M, Z.land_ones by lia.
  destruct A as [[-> _]|[[-> _]|[-> ->]]].
  - change (Z.shiftr (Z.shiftl (data mod 2^8) (8*off) mod 2^32) (8*off)
       mod 2^8 = data mod 2^8).
    change (8 * off + 8 <= 32) in Fit. rewrite low_store_bytes_survive_lane_shift by lia.
    apply Z.mod_mod. discriminate.
  - change (Z.shiftr (Z.shiftl (data mod 2^16) (8*off) mod 2^32) (8*off)
       mod 2^16 = data mod 2^16).
    change (8 * off + 16 <= 32) in Fit. rewrite low_store_bytes_survive_lane_shift by lia.
    apply Z.mod_mod. discriminate.
  - change (Z.shiftr data 0 mod 2^32 = data mod 2^32). now rewrite Z.shiftr_0_r.
Qed.

Lemma checker_masked_xor x m : Z.land (Z.lxor x (Z.land x m)) m = 0.
Proof.
  apply Z.bits_inj. intro bit. rewrite Z.bits_0, Z.land_spec, Z.lxor_spec, Z.land_spec.
  now destruct (Z.testbit x bit), (Z.testbit m bit).
Qed.

(* RV32I store with normal translation and an ordinary STD event in its
   allocation epoch. P1 readiness, the final writer and decode remain
   explicit obligations. The payload also covers both members of an
   lp_wbuf pair when sampled with their own address, func3 and data. *)
Theorem ordinary_store_action wb p earlier q r flag newer ds older data rs2 f off :
  prefix_ok wb p earlier = true ->
  q = cursor p earlier -> wb q = true ->
  replay 0 (data_step q r flag) (newer ++ ds :: older) data ->
  Forall (fun cycle => sd_port q r flag cycle = None) newer ->
  sd_port q r flag ds = Some rs2 ->
  aligned f off ->
  store_valid wb p earlier (Lane true 6 0 q) false false false false = true /\
  width f = 8 * 2^f /\ mask (width f) = spec_mask (8 * 2^f) /\
  strb f off mod 16 = Z.shiftl (Z.ones (2^f)) off /\
  Z.land (Z.lxor data (Z.land rs2 (spec_mask (8 * 2^f)))) (spec_mask (8 * 2^f)) = 0 /\
  Z.shiftr (aligned_data f off data) (8*off) mod 2^(width f) =
    Z.land rs2 (spec_mask (8 * 2^f)).
Proof.
  intros Prefix Ptr Ready Run Quiet Final A.
  pose proof (captured_operand _ _ _ _ _ _ _ _ Run Quiet Final) as ->.
  destruct (aligned_lanes _ _ A) as [W [M [_ [St [Fits _]]]]].
  split.
  - apply store_enabled. cbn. intuition.
  - rewrite <- W, Fits. repeat split; auto using checker_masked_xor, aligned_readback.
Qed.

(* No RV32A: use the discriminator for nonstores that the actual LSU uses.
   This also includes LR (amo=2), which only reads. *)
Lemma no_store_action wb p earlier l flush suppress lrsc pass :
  is_store l = false ->
  store_valid wb p earlier l flush suppress lrsc pass = false.
Proof. intro H. unfold store_valid, cm_match. now rewrite H. Qed.

(* Non-vacuity at STQ wrap and rejection behind an unready older store. *)
Example wrap_pair :
  store_valid (fun _ => true) 63 [Lane true 6 0 63; Lane true 2 0 0]
    (Lane true 6 0 0) false false false false = true.
Proof. reflexivity. Qed.
Example stalled_pair :
  store_valid (fun q => q =? 0) 63 [Lane true 6 0 63]
    (Lane true 6 0 0) false false false false = false.
Proof. reflexivity. Qed.
Print Assumptions ordinary_store_action.
Print Assumptions store_enabled.
Print Assumptions store_flush.
Print Assumptions no_store_action.
