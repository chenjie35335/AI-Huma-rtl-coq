(* Native RV32 mul_core cycle, using the generated evaluator. is_word is
   tied low because the RV64 MULW instruction is absent in this domain.
   The abstract product uses mathematical integers and floor division,
   which also extracts the top half of a negative two's-complement result. *)
From Stdlib Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From coqutil.Z Require Import BitOps.
Require Import mul_core_Verification.
Import ListNotations SZNotations.
#[local] Existing Instance native_vids.
#[local] Existing Instance native_vidops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Definition inputs f a b : State := HMapStr
 [(0%nat,HMapBits #{f,2,false}); (1%nat,HMapBits #{0,1,false});
  (2%nat,HMapBits #{a,32,false});(3%nat,HMapBits #{b,32,false})].
Definition start f a b : IFF := (hupds (hfilter generated_inputs (inputs f a b)) HMapEmpty, HMapEmpty).

Definition resize w x := szBAnd (szCastV #{w,32,true} x) #{Z.ones w,w,false}.
Definition ext x s :=
  szUnsigned (szSigned (szUnsigned
    (resize 33 (szBOr
       (szBOr #{0,33,false}
         (szBShl (szUnsigned (resize 33 (szBLAnd s (szSelect #{x,32,false} 31)))) #{32,32,false}))
       (szBShl (szUnsigned (resize 33 #{x,32,false})) #{0,32,false}))))).
Definition sx w x := szSigned (resize w (szSigned x)).
Definition prod_raw w x y := szUnsigned (szSigned (resize w (szBMul (sx w x) (sx w y)))).
Definition fbit (b:bool) := #{Z.b2z b,1,false}.
Definition snapshot f a b sa sb ea eb p : IFF :=
  (HMapStr [(0%nat,HMapBits #{f,2,false}); (1%nat,HMapBits #{0,1,false});
            (2%nat,HMapBits #{a,32,false});(3%nat,HMapBits #{b,32,false});
            (5%nat,HMapBits sa); (6%nat,HMapBits sb);
            (7%nat,HMapBits ea); (8%nat,HMapBits eb); (9%nat,HMapBits p);
            (4%nat,HMapBits (if f =? 0 then szRange p 31 0 else szRange p 63 32))], HMapEmpty).
Inductive Op := MUL | MULH | MULHSU | MULHU.
Definition code op := match op with MUL => 0 | MULH => 1 | MULHSU => 2 | MULHU => 3 end.
Definition s1 op := match op with MULH | MULHSU => true | _ => false end.
Definition s2 op := match op with MULH => true | _ => false end.
Definition run op a b :=
  let sa := fbit (s1 op) in let sb := fbit (s2 op) in
  let ea := ext a sa in let eb := ext b sb in
  snapshot (code op) a b sa sb ea eb (prod_raw 64 ea eb).
Lemma evaluator_pass (again:bool) op a b :
  generated_evaluator NoChildren
    (if again then run op a b else start (code op) a b) = Sret (run op a b).
Proof. destruct again,op; cbv -[szBEq szBLAnd szBLOr szBShl szBOr szBAnd szBMul szSelect szRange szSigned szUnsigned szCastV szCastD szIsZero]; reflexivity. Qed.

Theorem cycle_exact op a b snap :
  generated_cycle NoChildren (inputs (code op) a b) HMapEmpty snap <-> snap = run op a b.
Proof.
  pose proof (evaluator_pass false op a b) as init.
  pose proof (evaluator_pass true op a b) as fixpoint.
  change (generated_evaluator NoChildren (start (code op) a b) = Sret (run op a b)) in init.
  change (generated_evaluator NoChildren (run op a b) = Sret (run op a b)) in fixpoint.
  change (LFP (start (code op) a b) (generated_evaluator NoChildren) snap <-> snap = run op a b).
  split.
  - intros [steps fixed].
    assert (H : snap = start (code op) a b \/ snap = run op a b).
    { clear fixed. induction steps as [|prev next _ IH Hnext].
      - now left.
      - right. destruct IH as [-> | ->]; congruence. }
    destruct H as [-> | ->]; congruence.
  - intros ->. split; [eapply chain_step; [apply chain_bottom|exact init]|exact fixpoint].
Qed.

Lemma mask_33 x : resize 33 #{x,33,false} = #{x mod 2^33,33,false}.
Proof.
  change (#{Z.land ((x mod 2^33) mod 2^33) (Z.ones 33),33,false} = #{x mod 2^33,33,false}).
  rewrite Z.land_ones by lia. now rewrite !Zmod_mod.
Qed.
Lemma extend_33 x s : 0 <= x < 2^32 ->
  ext x (fbit s) = #{Z.b2z (s && Z.testbit x 31) * 2^32 + x,33,false}.
Proof.
  intro X.
  assert (E : szBLAnd (fbit s) (szSelect #{x,32,false} 31) = fbit (s && Z.testbit x 31)).
  { change (szBLAnd (fbit s) (fbit (Z.testbit (x mod 2^32) 31)) = fbit (s && Z.testbit x 31)).
    rewrite (Z.mod_small x _ X). destruct s,(Z.testbit x 31); reflexivity. }
  assert (Y : 0 <= x < 2^33) by lia.
  assert (B : resize 33 #{x,32,false} = #{x,33,false}).
  { change (#{Z.land (((x mod 2^32) mod 2^33) mod 2^33) (Z.ones 33),33,false} = #{x,33,false}).
    rewrite Z.land_ones by lia. rewrite !Zmod_mod.
    now rewrite (Z.mod_small x _ X), (Z.mod_small x _ Y). }
  unfold ext. rewrite E, B.
  set (hi := Z.b2z (s && Z.testbit x 31)).
  assert (U : 0 <= hi <= 1) by (unfold hi; destruct (s && Z.testbit x 31); cbn; lia).
  assert (H : 0 <= hi * 2^32 < 2^33) by lia.
  assert (C : szBShl (szUnsigned (resize 33 (fbit (s && Z.testbit x 31)))) #{32,32,false} =
              #{hi * 2^32,33,false}).
  { unfold hi. destruct (s && Z.testbit x 31); reflexivity. }
  rewrite C.
  change (resize 33 #{Z.lor (((Z.lor 0 (((hi * 2^32) mod 2^33) mod 2^33)) mod 2^33) mod 2^33)
                   (((Z.shiftl (x mod 2^33) 0) mod 2^33) mod 2^33),33,false} = #{hi * 2^32 + x,33,false}).
  rewrite Z.lor_0_l, Z.shiftl_0_r, !Zmod_mod, (Z.mod_small _ _ H), (Z.mod_small x _ Y).
  assert (L : Z.land (hi * 2^32) x = 0).
  { apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
    destruct (Z.lt_ge_cases i 32).
    - rewrite <- Z.shiftl_mul_pow2 by lia. rewrite Z.shiftl_spec_low by lia. reflexivity.
    - replace x with (x mod 2^32) by (now apply Z.mod_small).
      rewrite Z.mod_pow2_bits_high by lia. apply andb_false_r. }
  rewrite <- Z.lxor_lor, <- Z.add_nocarry_lxor by exact L.
  rewrite mask_33. rewrite Z.mod_small by lia. reflexivity.
Qed.

Lemma se_mod w z : 0 < w -> signExtend w z mod 2^w = z mod 2^w.
Proof.
  intro W. unfold signExtend.
  rewrite Zminus_mod, Zmod_mod, <- Zminus_mod.
  now replace (z + 2^(w-1) - 2^(w-1)) with z by ring.
Qed.

Lemma sx_mod w n z : 0 < n < w ->
  szNorm (sx w #{z,n,false}) mod 2^w = signExtend n z mod 2^w.
Proof.
  intro H.
  assert (P : 0 < w) by lia.
  assert (O : Z.ones w mod 2^w = Z.ones w).
  { rewrite Z.ones_equiv. apply Z.mod_small. pose proof (Z.pow_pos_nonneg 2 w ltac:(lia) ltac:(lia)).
    unfold Z.pred. lia. }
  unfold sx, resize, szCastV, szSigned. cbn [zof szof snof]. rewrite (proj2 (Z.eqb_neq w n) ltac:(lia)).
  unfold szCast'. cbn [szof]. rewrite (proj2 (Z.leb_le n w) ltac:(lia)).
  unfold szBAnd, szNorm, szNormS, szNormZ. cbn [zof szof snof].
  rewrite Z.max_id, !O, !se_mod by lia.
  rewrite Z.land_ones by lia. rewrite !Zmod_mod.
  unfold signExtend. rewrite Z.add_mod_idemp_l by (apply Z.pow_nonzero; lia). reflexivity.
Qed.

Lemma clip_signed w v : 0 < w ->
  szUnsigned (szSigned (resize w #{v,w,true})) = #{v mod 2^w,w,false}.
Proof.
  intro P. assert (O : Z.ones w mod 2^w = Z.ones w).
  { rewrite Z.ones_equiv. apply Z.mod_small. pose proof (Z.pow_pos_nonneg 2 w ltac:(lia) ltac:(lia)).
    unfold Z.pred. lia. }
  unfold resize, szCastV. cbn [szof zof]. rewrite Z.eqb_refl.
  unfold szUnsigned,szSigned,szBAnd,szNorm,szNormS,szNormZ. cbn [zof szof snof].
  rewrite Z.max_id, !O, se_mod, Z.land_ones by lia. now rewrite !Zmod_mod.
Qed.

Lemma prod_correct w m n a b : 0 < m < w -> 0 < n < w ->
  prod_raw w #{a,m,false} #{b,n,false} =
    #{(signExtend m a * signExtend n b) mod 2^w,w,false}.
Proof.
  intros M N. unfold prod_raw, szBMul, szBin.
  assert (Width : forall k x, 0 < k < w -> szof (sx w #{x,k,false}) = w).
  { intros k x K. unfold sx,resize,szCastV,szSigned. cbn [szof zof snof].
    rewrite (proj2 (Z.eqb_neq w k) ltac:(lia)).
    unfold szCast'. cbn [szof]. rewrite (proj2 (Z.leb_le k w) ltac:(lia)).
    exact (Z.max_id w). }
  rewrite !Width by lia. rewrite Z.max_id.
  change (szUnsigned (szSigned (resize w #{szNorm (sx w #{a,m,false}) * szNorm (sx w #{b,n,false}),w,true})) =
     #{(signExtend m a * signExtend n b) mod 2^w,w,false}).
  rewrite clip_signed by lia. f_equal.
  rewrite Z.mul_mod, !sx_mod by (try lia; apply Z.pow_nonzero; lia).
  symmetry. apply Z.mul_mod. apply Z.pow_nonzero. lia.
  all: lia.
Qed.

Definition operand (s:bool) x := if s then signExtend 32 x else x.
Lemma operand_correct x (s:bool) :
  0 <= x < 2^32 -> signExtend 33 (Z.b2z (s && Z.testbit x 31) * 2^32 + x) = operand s x.
Proof.
  intro Bound. unfold operand. destruct s.
  - rewrite andb_true_l, Z.testbit_spec' by lia. unfold signExtend.
    change (0 <= x < 4294967296) in Bound.
    change ((((x / 2147483648) mod 2 * 4294967296 + x + 4294967296) mod 8589934592 - 4294967296)
            = (x + 2147483648) mod 4294967296 - 2147483648).
    destruct (Z_lt_ge_dec x 2147483648).
    + rewrite Z.div_small by lia. change ((x + 4294967296) mod 8589934592 - 4294967296 = (x + 2147483648) mod 4294967296 - 2147483648). rewrite !Z.mod_small by lia. lia.
    + assert (Q : x / 2147483648 = 1) by (symmetry; eapply Z.div_unique with (r:=x-2147483648); lia).
      rewrite Q. change ((4294967296 + x + 4294967296) mod 8589934592 - 4294967296 = (x + 2147483648) mod 4294967296 - 2147483648).
      rewrite <- (Z.mod_unique (4294967296+x+4294967296) 8589934592 1 x ltac:(lia) ltac:(lia)).
      rewrite <- (Z.mod_unique (x+2147483648) 4294967296 1 (x-2147483648) ltac:(lia) ltac:(lia)). lia.
  - change (signExtend 33 x = x). exact (signExtend_nop 32 33 x ltac:(lia) ltac:(lia)).
Qed.

Definition product op a b := operand (s1 op) a * operand (s2 op) b.
Definition expected op a b :=
  match op with
  | MUL => product op a b mod 2^32
  | _ => (product op a b / 2^32) mod 2^32
  end.
Lemma halves z :
  (z mod 2^64 / 2^32) mod 2^32 = (z / 2^32) mod 2^32.
Proof.
  replace z with (z mod 2^64 + (z / 2^64 * 2^32) * 2^32) at 2 by
    (symmetry; transitivity (2^64 * (z / 2^64) + z mod 2^64); [apply Z.div_mod; lia|ring]).
  rewrite Z.div_add by lia. rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma observe_run op a b : 0 <= a < 2^32 -> 0 <= b < 2^32 ->
  sfind 4%nat (fst (run op a b)) = Sret (HMapBits #{expected op a b,32,false}).
Proof.
  intros A B. unfold run. rewrite !extend_33 by assumption.
  rewrite prod_correct by lia. rewrite !operand_correct by assumption.
  fold (product op a b).
  set (p := product op a b).
  change (Sret (HMapBits (if code op =? 0 then szRange #{p mod 2^64,64,false} 31 0
           else szRange #{p mod 2^64,64,false} 63 32)) =
          (Sret (HMapBits #{expected op a b,32,false}) : trsOk State)).
  unfold expected. fold p. unfold szRange, szNorm, szNormZ. cbn [zof szof snof].
  rewrite Zmod_mod, !bitSlice_alt by lia.
  unfold bitSlice'.
  destruct op.
  - change (Sret (HMapBits #{(p mod 2^64 / 1) mod 2^32,32,false}) =
          (Sret (HMapBits #{p mod 2^32,32,false}) : trsOk State)).
    rewrite Z.div_1_r, Z.mod_mod_divide; [reflexivity|exists (2^32); reflexivity].
  - rewrite halves. reflexivity.
  - rewrite halves. reflexivity.
  - rewrite halves. reflexivity.
Qed.

Lemma defined_unsigned w z : 0 <= z < 2^w ->
  bits_defined false w (Sret (HMapBits #{z,w,false})) = true.
Proof.
  intros [Low High]. unfold bits_defined. cbn [zof szof snof].
  rewrite Z.eqb_refl, (proj2 (Z.leb_le 0 z) Low), (proj2 (Z.ltb_lt z _) High). reflexivity.
Qed.
Lemma input_ok op a b : 0 <= a < 2^32 -> 0 <= b < 2^32 ->
  inputs_defined (inputs (code op) a b) = true.
Proof.
  intros A B. change (bits_defined false 2 (Sret (HMapBits #{code op,2,false})) &&
    (bits_defined false 32 (Sret (HMapBits #{a,32,false})) &&
    (bits_defined false 32 (Sret (HMapBits #{b,32,false})) && true)) = true).
  rewrite !defined_unsigned by (try assumption; destruct op; cbn; lia). reflexivity.
Qed.

Lemma snapshot_ok f a b sa sb ea eb p :
   0 <= f < 2^2 -> 0 <= a < 2^32 -> 0 <= b < 2^32 ->
   0 <= ea < 2^33 -> 0 <= eb < 2^33 -> 0 <= p < 2^64 ->
   settled_defined (fst (snapshot f a b (fbit sa) (fbit sb)
               #{ea,33,false} #{eb,33,false} #{p,64,false})) = true.
Proof.
  intros F A B EA EB P.
  set (v := if f =? 0 then szRange #{p,64,false} 31 0 else szRange #{p,64,false} 63 32).
  assert (V : bits_defined false 32 (Sret (HMapBits v)) = true).
  { unfold v. destruct (f =? 0); unfold szRange; rewrite bitSlice_alt by lia;
      unfold bitSlice'; apply defined_unsigned; apply Z.mod_pos_bound; lia. }
  let ok := constr:(fun w z => bits_defined false w (Sret (HMapBits #{z,w,false}))) in
  change (ok 2 f && (ok 1 0 && (ok 32 a && (ok 32 b &&
    (bits_defined false 32 (Sret (HMapBits v)) && (ok 1 (Z.b2z sa) &&
      (ok 1 (Z.b2z sb) && (ok 33 ea && (ok 33 eb && (ok 64 p && true))))))))) = true).
  rewrite V, (defined_unsigned _ _ F), (defined_unsigned _ _ A), (defined_unsigned _ _ B),
          (defined_unsigned _ _ EA), (defined_unsigned _ _ EB), (defined_unsigned _ _ P).
  destruct sa,sb; reflexivity.
Qed.

Theorem mul_core_exact op a b : 0 <= a < 2^32 -> 0 <= b < 2^32 ->
  inputs_defined (inputs (code op) a b) = true /\
  (exists sample, generated_sample NoChildren (inputs (code op) a b) HMapEmpty sample) /\
  forall sample, generated_sample NoChildren (inputs (code op) a b) HMapEmpty sample ->
    sfind 4%nat (fst (sample_state sample)) = Sret (HMapBits #{expected op a b,32,false}).
Proof.
  intros A B. split; [now apply input_ok|]. split.
  - exists {| sample_state := run op a b |}. split.
    + apply cycle_exact. reflexivity.
    + split; [|exact I]. cbn [sample_state]. unfold run.
      rewrite !extend_33 by assumption. rewrite prod_correct by lia.
      apply snapshot_ok; try assumption.
      * destruct op; cbn; lia.
      * destruct (s1 op && Z.testbit a 31); unfold Z.b2z; lia.
      * destruct (s2 op && Z.testbit b 31); unfold Z.b2z; lia.
      * apply Z.mod_pos_bound. lia.
  - intros sample [C _]. apply cycle_exact in C. rewrite C. now apply observe_run.
Qed.
Print Assumptions mul_core_exact.
