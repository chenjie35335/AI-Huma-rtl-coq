Require Import coqutil.Z.BitOps.
(* Evaluate the generated RV32 RiscvTrans continuous assignments for
   LoadStore.memRead. Only successful wire settling and the two incoming
   32-bit values are required. *)
From Coq Require Import List ZArith Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaCsrChecker HumaStoreChecker.
Require Import RiscvTrans_Circuit.
Local Open Scope Z_scope.
#[local] Existing Instance HumaCsrChecker.vids.
#[local] Existing Instance HumaCsrChecker.vops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Opaque wfind.

Module ReferenceLoad.
Section Read.
Context (decls : Decls) (fs : Funcs) (pos : hpath) (iw : IFW) (updates : NW).
Let rd := wfind decls pos iw updates.
Let ev := evalExpr decls fs pos iw updates.
Definition stable xs := forall n x e,
  item_at n xs = Some (net x e) -> rd x = ev e.
Hypothesis H153 : stable items_153.
Hypothesis H155 : stable items_155.
Hypothesis H157 : stable items_157.

Ltac at_wire xs H n :=
  let m := eval cbn [item_at xs] in (item_at n xs) in
  lazymatch m with
  | Some (VModuleItemNonPort (VNonPortModuleOrGenerateItem (VModuleOrGenerateItemCommon
    (VModuleCommonItemContAssign (VContAssignNet (VAssignsOne (VAssignO (sv_expr_id ?x) ?e))))))) =>
      rewrite (H n x e eq_refl); unfold ev; cbn [evalExpr sv_expr_id econs sfbits evalPriLiteral]; fold rd
  end.

Lemma low_two a : 0 <= a < 2^32 ->
  szRange (Build_SZ a 32 false) 1 0 = Build_SZ (a mod 4) 2 false.
Proof.
  intros R. change (Build_SZ (Z.land (Z.shiftr (a mod 2^32) 0) (Z.ones 2)) 2 false =
      Build_SZ (a mod 4) 2 false).
  rewrite Z.shiftr_0_r, Z.land_ones, (Z.mod_small _ _ R) by lia. reflexivity.
Qed.

Lemma byte_offset a : 0 <= a < 2^32 -> rd w__T_399 = bv 32 a ->
  rd w_offset_1 = bv 5 (8 * (a mod 4)).
Proof.
  intros R A. at_wire items_153 H153 22%nat. rewrite A.
  cbn [hbits bv sfbits].
  match goal with |- context[hrange ?v ?h ?l] =>
    assert (Range : hrange v h l = HMapBits (Build_SZ (a mod 4) 2 false)) by
      (change (HMapBits (szRange (Build_SZ a 32 false) 1 0) = HMapBits (Build_SZ (a mod 4) 2 false)); now rewrite (low_two _ R));
    rewrite Range end.
  pose proof (Z.mod_pos_bound a 4 ltac:(lia)).
  assert (a mod 4 = 0 \/ a mod 4 = 1 \/ a mod 4 = 2 \/ a mod 4 = 3) by lia.
  destruct H0 as [-> | [-> | [-> | ->]]]; reflexivity.
Qed.

Lemma shifted a d : 0 <= a < 2^32 -> 0 <= d < 2^32 ->
  rd w__T_399 = bv 32 a -> rd w_io_mem_read_data = bv 32 d ->
  rd w__T_272 = bv 32 (Z.shiftr d (8 * (a mod 4))).
Proof.
  intros A D VA W. at_wire items_153 H153 23%nat.
  rewrite (byte_offset a A VA), W.
  change (bv 32 (Z.shiftr (d mod 2^32) ((8 * (a mod 4)) mod 2^5)) =
          bv 32 (Z.shiftr d (8 * (a mod 4)))).
  pose proof (Z.mod_pos_bound a 4 ltac:(lia)).
  rewrite (Z.mod_small _ _ D), (Z.mod_small (8 * (a mod 4))) by lia. reflexivity.
Qed.

Lemma extend x : 0 <= x < 2^32 -> rd w__T_272 = bv 32 x ->
  rd w__GEN_17783 = bv 64 x.
Proof.
  intros R X. at_wire items_153 H153 24%nat. rewrite X.
  change (Sret (HMapBits (cast64 (szBOr (Build_SZ 0 64 false)
     (szBShl (cast64 (Build_SZ x 32 false)) (Build_SZ 0 32 false))))) = bv 64 x).
  assert (R64 : 0 <= x < 2^64) by lia.
  assert (P: cast64 (Build_SZ x 32 false) = Build_SZ x 64 false)
    by (apply mask64_unsigned_value; lia).
  rewrite P.
  assert (Q: szBOr (Build_SZ 0 64 false)
    (szBShl (Build_SZ x 64 false) (Build_SZ 0 32 false)) = Build_SZ x 64 false).
  { change (Build_SZ (Z.lor 0 (((Z.shiftl (x mod 2^64) 0) mod 2^64) mod 2^64)) 64 false =
        Build_SZ x 64 false).
    rewrite Z.lor_0_l, Z.shiftl_0_r. rewrite !Z.mod_mod by discriminate.
    rewrite (Z.mod_small _ _ R64). reflexivity. }
  rewrite Q. unfold cast64. rewrite mask64_unsigned_value by lia. reflexivity.
Qed.

Theorem read_lanes a d : 0 <= a < 2^32 -> 0 <= d < 2^32 ->
  rd w__T_399 = bv 32 a -> rd w_io_mem_read_data = bv 32 d ->
  let x := Z.shiftr d (8 * (a mod 4)) in
  rd w_data = bv 64 (x mod 2^8) /\
  rd w_data_1 = bv 64 (x mod 2^16) /\
  rd w_data_2 = bv 64 (x mod 2^32).
Proof.
  intros A D VA W x.
  assert (R: 0 <= x < 2^32).
  { split; [apply Z.shiftr_nonneg; lia|].
    unfold x. pose proof (Z.mod_pos_bound a 4 ltac:(lia)).
    rewrite Z.shiftr_div_pow2 by lia.
    apply Z.le_lt_trans with d; [|lia].
    pose proof (Z.pow_pos_nonneg 2 (8 * (a mod 4)) ltac:(lia) ltac:(lia)).
    apply Z.div_le_upper_bound; nia. }
  pose proof (extend x R (shifted a d A D VA W)) as E.
  assert (R64: 0 <= x < 2^64) by lia.
  split; [at_wire items_153 H153 25%nat |split; [at_wire items_155 H155 39%nat |at_wire items_157 H157 49%nat]].
  all: rewrite E.
  - change (bv 64 (Z.land ((x mod 2^64) mod 2^64) (Z.ones 8)) = bv 64 (x mod 2^8)).
    now rewrite Z.land_ones, Zmod_mod, (Z.mod_small _ _ R64) by lia.
  - change (bv 64 (Z.land ((x mod 2^64) mod 2^64) (Z.ones 16)) = bv 64 (x mod 2^16)).
    now rewrite Z.land_ones, Zmod_mod, (Z.mod_small _ _ R64) by lia.
  - change (bv 64 (Z.land ((x mod 2^64) mod 2^64) (Z.ones 32)) = bv 64 (x mod 2^32)).
    now rewrite Z.land_ones, Zmod_mod, (Z.mod_small _ _ R64) by lia.
Qed.

Hypothesis H159 : stable items_159.
Hypothesis H161 : stable items_161.

Definition extend32 (prefix y : Z) :=
  Z.lor prefix y mod 2^32.

Lemma low_bits x w :
  0 <= x < 2^64 -> 0 <= w ->
  szRange (Build_SZ x 64 false) (w-1) 0 = Build_SZ (x mod 2^w) w false.
Proof.
  intros R W. unfold szRange. rewrite BitOps.bitSlice_alt by lia.
  unfold BitOps.bitSlice'. replace (w-1-0+1) with w by lia.
  replace (w-1+1-0) with w by lia.
  change (Build_SZ ((x mod 2^64 / 1) mod 2^w) w false = Build_SZ (x mod 2^w) w false).
  now rewrite (Z.mod_small _ _ R), Z.div_1_r.
Qed.

Definition cast32 z :=
  szUnsigned (szBAnd (szCastV (Build_SZ 32 32 true) z) (Build_SZ (2^32-1) 32 false)).

Lemma pack32 x w p :
  0 <= x < 2^w -> (w = 8 \/ w = 16) ->
  cast32 (szBOr (Build_SZ p 32 false)
    (szBShl (cast32 (szRange (Build_SZ x 64 false) (w-1) 0)) (Build_SZ 0 32 false))) =
  Build_SZ (extend32 (p mod 2^32) x) 32 false.
Proof.
  intros R W.
  assert (R32 : 0 <= x < 2^32) by (destruct W as [-> | ->]; lia).
  rewrite low_bits by lia. rewrite (Z.mod_small _ _ R).
  assert (I : cast32 (Build_SZ x w false) = Build_SZ x 32 false).
  { destruct W as [-> | ->].
    - change (Build_SZ (Z.land (((x mod 2^8) mod 2^32) mod 2^32) (Z.ones 32)) 32 false =
              Build_SZ x 32 false).
      rewrite (Z.mod_small _ _ R), Z.land_ones, !Zmod_mod, (Z.mod_small _ _ R32) by lia. reflexivity.
    - change (Build_SZ (Z.land (((x mod 2^16) mod 2^32) mod 2^32) (Z.ones 32)) 32 false =
              Build_SZ x 32 false).
      rewrite (Z.mod_small _ _ R), Z.land_ones, !Zmod_mod, (Z.mod_small _ _ R32) by lia. reflexivity. }
  rewrite I.
  change (Build_SZ (Z.land ((Z.lor ((p mod 2^32) mod 2^32)
    (((Z.shiftl (x mod 2^32) 0) mod 2^32) mod 2^32) mod 2^32) mod 2^32) (Z.ones 32)) 32 false =
    Build_SZ (extend32 (p mod 2^32) x) 32 false).
  rewrite Z.shiftl_0_r, Z.land_ones, !Zmod_mod, (Z.mod_small _ _ R32) by lia. reflexivity.
Qed.

Lemma signed_byte x : 0 <= x < 2^8 -> rd w_data = bv 64 x ->
  rd w__T_285 = bv 32 (extend32 (if Z.testbit x 7 then 0xffffff00 else 0) x).
Proof.
  intros R X.
  assert (S : rd w_signBit = bv 1 (Z.b2z (Z.testbit x 7))).
  { at_wire items_153 H153 30%nat. rewrite X.
    change (bv 1 (Z.b2z (Z.testbit (x mod 2^64) 7)) = bv 1 (Z.b2z (Z.testbit x 7))).
    rewrite Z.mod_small by lia. reflexivity. }
  assert (P : rd w__T_284 = bv 24 (if Z.testbit x 7 then 0xffffff else 0)).
  { at_wire items_153 H153 31%nat. rewrite S. destruct (Z.testbit x 7); reflexivity. }
  at_wire items_153 H153 32%nat. rewrite P,X.
  destruct (Z.testbit x 7).
  - exact (f_equal (fun v => Sret (HMapBits v)) (pack32 x 8 0xffffff00 R (or_introl eq_refl))).
  - exact (f_equal (fun v => Sret (HMapBits v)) (pack32 x 8 0 R (or_introl eq_refl))).
Qed.

Lemma signed_half x : 0 <= x < 2^16 -> rd w_data_1 = bv 64 x ->
  rd w__T_308 = bv 32 (extend32 (if Z.testbit x 15 then 0xffff0000 else 0) x).
Proof.
  intros R X.
  assert (S : rd w_signBit_1 = bv 1 (Z.b2z (Z.testbit x 15))).
  { at_wire items_155 H155 40%nat. rewrite X.
    change (bv 1 (Z.b2z (Z.testbit (x mod 2^64) 15)) = bv 1 (Z.b2z (Z.testbit x 15))).
    rewrite Z.mod_small by lia. reflexivity. }
  assert (P : rd w__T_307 = bv 16 (if Z.testbit x 15 then 0xffff else 0)).
  { at_wire items_155 H155 41%nat. rewrite S. destruct (Z.testbit x 15); reflexivity. }
  at_wire items_155 H155 42%nat. rewrite P,X.
  destruct (Z.testbit x 15).
  - exact (f_equal (fun v => Sret (HMapBits v)) (pack32 x 16 0xffff0000 R (or_intror eq_refl))).
  - exact (f_equal (fun v => Sret (HMapBits v)) (pack32 x 16 0 R (or_intror eq_refl))).
Qed.

Lemma unsigned_byte x : 0 <= x < 2^8 -> rd w_data = bv 64 x -> rd w__T_350 = bv 32 x.
Proof.
  intros R X. at_wire items_159 H159 56%nat. rewrite X.
  pose proof (pack32 x 8 0 R (or_introl eq_refl)) as E.
  unfold extend32 in E. rewrite Z.lor_0_l, (Z.mod_small x) in E by lia.
  exact (f_equal (fun v => Sret (HMapBits v)) E).
Qed.

Lemma unsigned_half x : 0 <= x < 2^16 -> rd w_data_1 = bv 64 x -> rd w__T_371 = bv 32 x.
Proof.
  intros R X. at_wire items_161 H161 63%nat. rewrite X.
  pose proof (pack32 x 16 0 R (or_intror eq_refl)) as E.
  unfold extend32 in E. rewrite Z.lor_0_l, (Z.mod_small x) in E by lia.
  exact (f_equal (fun v => Sret (HMapBits v)) E).
Qed.

(* Each candidate is the value before the reference's destination mux.
   The decoder and the register file must still select this candidate. *)
Theorem integer_load_candidates a d :
  0 <= a < 2^32 -> 0 <= d < 2^32 ->
  rd w__T_399 = bv 32 a -> rd w_io_mem_read_data = bv 32 d ->
  let x := Z.shiftr d (8 * (a mod 4)) in
  let b := x mod 2^8 in
  let h := x mod 2^16 in
  rd w__T_285 = bv 32 (extend32 (if Z.testbit b 7 then 0xffffff00 else 0) b) /\
  rd w__T_308 = bv 32 (extend32 (if Z.testbit h 15 then 0xffff0000 else 0) h) /\
  rd w_data_2 = bv 64 (x mod 2^32) /\
  rd w__T_350 = bv 32 b /\
  rd w__T_371 = bv 32 h.
Proof.
  intros A D VA W x b h.
  destruct (read_lanes a d A D VA W) as [B [H Word]].
  assert (RB : 0 <= b < 2^8) by (apply Z.mod_pos_bound; lia).
  assert (RH : 0 <= h < 2^16) by (apply Z.mod_pos_bound; lia).
  split; [exact (signed_byte b RB B)|].
  split; [exact (signed_half h RH H)|].
  split; [exact Word|].
  split; [exact (unsigned_byte b RB B)|exact (unsigned_half h RH H)].
Qed.
End Read.
End ReferenceLoad.
Print Assumptions ReferenceLoad.integer_load_candidates.
