From Stdlib Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut.Divider Require Import Verification.
From Huma Require Import HumaDiv.
From coqutil.Z Require Import BitOps.
Import ListNotations SZNotations SignalIds.
Local Open Scope Z_scope.
Module NativeDivision.
Definition u z w := #{z,w,false}.
Definition resize w x := szBAnd (szCastV (u w 32) x) (u (Z.ones w) w).
Definition put w x n := szBShl (resize w x) (u n 32).
Definition pair w x y := resize w (szBOr (szBOr (u 0 w) (put w x 1)) (put w y 0)).
Definition shifted_val r q := pair 33 (u r 32) (szSelect (u q 32) 31).
Definition wide d := resize 33 (szBOr (u 0 33) (put 33 (u d 32) 0)).
Definition fval t d := szBGe t (wide d).
Definition rval t d f :=
  if szIsZero f then szRange t 31 0 else resize 32 (resize 33 (szBSub t (wide d))).
Definition qval q f := pair 32 (szRange (u q 32) 30 0) f.
Definition inputs r q d :=
  [(rem_in, HMapBits (u r 32)); (qd_in, HMapBits (u q 32)); (divisor,HMapBits (u d 32))].
Definition frame r q d t f a b : IFF :=
  (HMapStr (inputs r q d ++ [(shifted,HMapBits t); (fits,HMapBits f);
    (rem_out,HMapBits a); (qd_out,HMapBits b)]),HMapEmpty).
Definition stimulus r q d : IFF := (HMapStr (inputs r q d), HMapEmpty).
Definition body := match generated_module with VModuleDeclAnsi _ _ _ items => items end.
Fixpoint last (items : @VModuleItems vid) :=
 match items with VModuleItemsOne i => i | VModuleItemsCons _ ys => last ys end.
Definition stmts := match last body with
| VModuleItemNonPort (VNonPortModuleOrGenerateItem (VModuleOrGenerateItemCommon
 (VModuleCommonItemAlways VAlwaysComb (VStatementO (VStatementSeqBlock xs))))) => xs
| _ => [] end.
Definition atn n := nth n stmts (VStatementSeqBlock []).
Definition start (again : bool) r q d t f a b :=
 if again then fst (frame r q d t f a b) else fst (stimulus r q d).
Definition run_s iw := trsVStatementItem generated_decls fmapEmpty HMapEmpty [] iw true.
Definition putval k v : trsOk (NW * Flops * Value) :=
  Sret (HMapStr [(k,HMapBits v)], HMapEmpty, HMapEmpty).
Lemma s0 again r q d t f a b :
  run_s (start again r q d t f a b) (atn 0) HMapEmpty = putval shifted (shifted_val r q).
Proof. destruct again; reflexivity. Qed.
Lemma s1 again r q d t f a b h :
  run_s (start again r q d t f a b) (atn 1) (HMapStr [(shifted,HMapBits (u h 33))]) =
  putval fits (fval (u h 33) d).
Proof. destruct again; reflexivity. Qed.
Lemma s2 again r q d t f a b h (hit : bool) :
  run_s (start again r q d t f a b) (atn 2)
   (HMapStr [(shifted,HMapBits (u h 33));(fits,HMapBits (u (Z.b2z hit) 1))]) =
  putval rem_out (rval (u h 33) d (u (Z.b2z hit) 1)).
Proof. destruct again,hit; reflexivity. Qed.
Lemma s3 again r q d t f a b h hit z :
  run_s (start again r q d t f a b) (atn 3)
   (HMapStr [(shifted,HMapBits (u h 33));(fits,HMapBits (u (Z.b2z hit) 1));(rem_out,HMapBits z)]) =
  putval qd_out (qval q (u (Z.b2z hit) 1)).
Proof. destruct again; reflexivity. Qed.

Definition eval4 iw := iterate_update (run_s iw) (fun s => fst (fst s)) (HMapEmpty,HMapEmpty,HMapEmpty)
     hupds (fun nfr1 nfr2 => (nfupds (fst nfr1) (fst nfr2), snd nfr2))
     [atn 0;atn 1;atn 2;atn 3] HMapEmpty.
Lemma unfold_pass iw :
  generated_evaluator (iw,HMapEmpty) =
  match (match eval4 iw with
  | Sret v => Sret (fst (fst v),snd (fst v))
  | Fail e => Fail e end) with
  | Sret up => Sret (iffupds (iw,HMapEmpty) up)
  | Fail _ => Sret (iw,HMapEmpty) end.
Proof. destruct iw; reflexivity. Qed.
Lemma pass_parts again r q d t f a b h hit z out :
  shifted_val r q = u h 33 -> fval (u h 33) d = u (Z.b2z hit) 1 ->
  rval (u h 33) d (u (Z.b2z hit) 1) = z -> qval q (u (Z.b2z hit) 1) = out ->
  generated_evaluator (start again r q d t f a b,HMapEmpty) =
    Sret (frame r q d (u h 33) (u (Z.b2z hit) 1) z out).
Proof.
  intros H F R Q. rewrite unfold_pass.
  unfold eval4. cbn [iterate_update]. rewrite s0,H.
  cbn [putval fst hupds]. rewrite s1, F.
  cbn [putval fst].
  match goal with |- context [run_s _ (atn 2) ?nw] =>
    let E := type of (s2 again r q d t f a b h hit) in
    lazymatch E with run_s _ _ ?nw2 = _ => change nw with nw2 end end.
  rewrite s2,R. cbn [putval fst].
  match goal with |- context [run_s _ (atn 3) ?nw] =>
    let E := type of (s3 again r q d t f a b h hit z) in
    lazymatch E with run_s _ _ ?nw2 = _ => change nw with nw2 end end.
  rewrite s3,Q.
  destruct again; reflexivity.
Qed.
Lemma resize_ok w k x : 0 < w -> 0 < k ->
  resize w (u x k) = u ((x mod 2^k) mod 2^w) w.
Proof.
  intros W K. unfold resize,szCastV,u. cbn [zof szof snof].
  destruct (w =? k) eqn:E.
  - apply Z.eqb_eq in E. subst k.
    unfold szBAnd, szNorm, szNormZ. cbn [snof szof zof]. rewrite Z.max_id.
    assert (O : 0 <= Z.ones w < 2^w).
    { rewrite Z.ones_equiv. pose proof (Z.pow_pos_nonneg 2 w ltac:(lia) ltac:(lia)). lia. }
    rewrite !Z.mod_mod by lia. rewrite (Z.mod_small _ _ O),Z.land_ones by lia.
    now rewrite Z.mod_mod by lia.
  - unfold szCast'. cbn [zof szof snof].
    destruct (k <=? w) eqn:C; unfold szLsb,szBAnd,szNorm,szNormZ; cbn [snof szof zof];
    rewrite Z.max_id;
    assert (O : 0 <= Z.ones w < 2^w) by
      (rewrite Z.ones_equiv; pose proof (Z.pow_pos_nonneg 2 w ltac:(lia) ltac:(lia)); lia);
    rewrite !Z.mod_mod by lia; rewrite (Z.mod_small _ _ O),Z.land_ones by lia;
    rewrite Z.mod_mod by lia.
    + reflexivity.
    + apply Z.leb_gt in C.
      f_equal. symmetry. apply Z.bits_inj. intro n.
      destruct (Z_lt_ge_dec n w).
      * rewrite !Z.mod_pow2_bits_low by lia. reflexivity.
      * rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.
Lemma sized w k x : 0 < k -> 0 < w -> 0 <= x < 2^k -> 0 <= x < 2^w ->
  resize w (u x k) = u x w.
Proof.
  intros K W X Y. rewrite resize_ok by lia.
  now rewrite (Z.mod_small _ _ X), (Z.mod_small _ _ Y).
Qed.
Lemma put_ok w k x n : 0 < k -> 0 < w -> 0 <= x < 2^k -> 0 <= x < 2^w ->
  0 <= n <= 1 -> put w (u x k) n = u (x * 2^n) w.
Proof.
  intros K W X Y N. unfold put. rewrite sized by lia.
  unfold szBShl, szNormZ, u. cbn [zof szof].
  rewrite (Z.mod_small _ _ Y), (Z.mod_small n (2^32)) by lia.
  now rewrite Z.shiftl_mul_pow2 by lia.
Qed.
Lemma or_ok w a b : 0 < w -> 0 <= a < 2^w -> 0 <= b < 2^w ->
  szBOr (u a w) (u b w) = u (Z.lor a b) w.
Proof.
  intros W A B. unfold szBOr,u,szNorm,szNormZ. cbn [snof zof szof].
  rewrite Z.max_id, !Z.mod_mod by lia.
  now rewrite (Z.mod_small _ _ A), (Z.mod_small _ _ B).
Qed.
Lemma pair_ok w k x y :
  0 < k -> 0 < w -> 0 <= x < 2^k -> 2*x < 2^w ->
  0 <= y <= 1 -> pair w (u x k) (u y 1) = u (2*x+y) w.
Proof.
  intros K W X C Y. assert (P : 2 <= 2^w).
  { replace 2 with (2^1) at 1 by reflexivity. apply Z.pow_le_mono_r; lia. }
  unfold pair. rewrite !put_ok by lia.
  assert (A : 2*x+y < 2^w).
  { replace w with (Z.succ (w-1)) in C |- * by lia.
    rewrite Z.pow_succ_r in C |- * by lia. lia. }
  replace (x * 2^1) with (2*x) by lia. replace (y * 2^0) with y by lia.
  rewrite or_ok by lia. rewrite Z.lor_0_l,or_ok by lia.
  replace (Z.lor (2*x) y) with (2*x+y).
  - apply sized; lia.
  - assert (y=0 \/ y=1) by lia. destruct H as [-> | ->]; destruct x; try lia; reflexivity.
Qed.
Lemma high_bit q : 0 <= q < 2^32 ->
  0 <= q / 2^31 <= 1 /\ szSelect (u q 32) 31 = u (q / 2^31) 1.
Proof.
  intro Q. assert (B : 0 <= q / 2^31 < 2).
  { split; [apply Z.div_pos|apply Z.div_lt_upper_bound]; lia. }
  split; [lia|].
  change (u (Z.b2z (Z.testbit (q mod 2^32) 31)) 1 = u (q / 2^31) 1).
  rewrite (Z.mod_small _ _ Q). destruct (Z.testbit q 31) eqn:E.
  - apply Z.testbit_true in E; [|lia]. rewrite (Z.mod_small _ _ B) in E. now rewrite E.
  - apply Z.testbit_false in E; [|lia]. rewrite (Z.mod_small _ _ B) in E. now rewrite E.
Qed.
Lemma low_bits w k x : 0 <= k <= w -> 0 <= x < 2^w ->
  szRange (u x w) (k-1) 0 = u (x mod 2^k) k.
Proof.
  intros K X. unfold szRange,szNorm,szNormZ,u. cbn [snof szof zof].
  rewrite (Z.mod_small _ _ X),bitSlice_alt by lia. unfold bitSlice'.
  rewrite Z.div_1_r. replace (k-1+1-0) with k by lia. replace (k-1-0+1) with k by lia.
  reflexivity.
Qed.
Lemma wide_ok d : 0 <= d < 2^32 -> wide d = u d 33.
Proof.
  intro D. unfold wide. rewrite put_ok by lia. rewrite or_ok by lia.
  rewrite Z.lor_0_l,Z.mul_1_r. apply sized; lia.
Qed.
Lemma compare_ok h d : 0 <= h < 2^33 -> 0 <= d < 2^32 ->
  fval (u h 33) d = u (Z.b2z (d <=? h)) 1.
Proof.
  intros H D. unfold fval. rewrite wide_ok by lia.
  change (u (Z.b2z ((h mod 2^33) >=? (d mod 2^33))) 1 = u (Z.b2z (d <=? h)) 1).
  rewrite !Z.mod_small by lia. now rewrite Z.geb_leb.
Qed.
Lemma rem_ok h d : 0 <= h < 2^33 -> 0 <= d < 2^32 ->
  rval (u h 33) d (u (Z.b2z (d <=? h)) 1) =
    u ((h-d*(if d <=? h then 1 else 0)) mod 2^32) 32.
Proof.
  intros H D. destruct (d <=? h) eqn:E.
  - apply Z.leb_le in E. rewrite Z.mul_1_r.
    change (resize 32 (resize 33 (szBSub (u h 33) (wide d))) = u ((h-d) mod 2^32) 32).
    rewrite wide_ok by lia. change (resize 32 (resize 33 (u (h mod 2^33 - d mod 2^33) 33)) =
      u ((h-d) mod 2^32) 32).
    rewrite (Z.mod_small h (2^33)), (Z.mod_small d (2^33)), sized by lia.
    rewrite resize_ok by lia. now rewrite (Z.mod_small (h-d) (2^33)) by lia.
  - rewrite Z.mul_0_r,Z.sub_0_r. exact (low_bits 33 32 h ltac:(lia) H).
Qed.
Definition hshift r q := 2*r + q/2^31.
Definition solve r q d :=
  let h := hshift r q in let f := d <=? h in
  let st := Divider.step d (r,q) in
    frame r q d (u h 33) (u (Z.b2z f) 1) (u (fst st) 32) (u (snd st) 32).
Lemma native_pass again r q d t f a b :
  0 <= r < 2^32 -> 0 <= q < 2^32 -> 0 <= d < 2^32 ->
  generated_evaluator (start again r q d t f a b,HMapEmpty) =
    Sret (solve r q d).
Proof.
  intros R Q D. destruct (high_bit q Q) as [B Sel].
  assert (H : 0 <= hshift r q < 2^33) by (unfold hshift; lia).
  apply pass_parts.
  - unfold shifted_val. rewrite Sel. apply pair_ok; lia.
  - apply compare_ok; lia.
  - exact (rem_ok _ _ H D).
  - unfold qval. change 30 with (31-1). rewrite (low_bits 32 31 q ltac:(lia) Q).
    change (pair 32 (u (q mod 2^31) 31) (u (Z.b2z (d <=? hshift r q)) 1) =
      u (2*(q mod 2^31)+(if d <=? hshift r q then 1 else 0)) 32).
    pose proof (Z.mod_pos_bound q (2^31) ltac:(lia)).
    destruct (d <=? hshift r q); apply pair_ok; cbn [Z.b2z]; lia.
Qed.
Definition word_state (st:Z*Z) :=
  0 <= fst st < 2^32 /\ 0 <= snd st < 2^32.
Lemma step_closed d st : word_state st -> word_state (Divider.step d st).
Proof.
  destruct st as [r q]. intros [R Q].
  unfold Divider.step,word_state. cbn [fst snd]. split.
  - apply Z.mod_pos_bound. lia.
  - unfold Divider.high. pose proof (Z.mod_pos_bound q 2147483648 ltac:(lia)).
    destruct (d <=? _); lia.
Qed.

Lemma exact_cycle r q d snap :
  0 <= r < 2^32 -> 0 <= q < 2^32 -> 0 <= d < 2^32 ->
  (generated_cycle (fst (stimulus r q d)) HMapEmpty snap <-> snap = solve r q d).
Proof.
  intros R Q D. set (st := Divider.step d (r,q)).
  set (h := hshift r q). set (f := Z.b2z (d <=? h)).
  assert (Start : generated_evaluator (stimulus r q d) = Sret (solve r q d)).
  { exact (native_pass false r q d (u 0 33) (u 0 1) (u 0 32) (u 0 32) R Q D). }
  assert (Stop : generated_evaluator (solve r q d) = Sret (solve r q d)).
  { exact (native_pass true r q d (u h 33) (u f 1) (u (fst st) 32) (u (snd st) 32) R Q D). }
  unfold generated_cycle.
  change (LFP (stimulus r q d) generated_evaluator snap /\ generated_defined generated_signal_fields (fst snap) <-> snap = solve r q d).
  split.
  - intros [[steps fixed] _].
    assert (Either : snap = stimulus r q d \/ snap = solve r q d).
    { clear fixed. induction steps as [|s t prev IH Ht].
      - now left.
      - right. destruct IH as [-> | ->]; congruence. }
    destruct Either as [-> | ->]; congruence.
  - intros ->. split.
    + split; [eapply chain_step; [constructor|exact Start]|exact Stop].
    + pose proof (step_closed d (r,q) (conj R Q)) as [A B].
      pose proof (proj1 (high_bit q Q)) as H.
      assert (T : 0 <= h < 2^33) by (unfold h,hshift; lia).
      assert (F : 0 <= f < 2^1) by (unfold f; destruct (d <=? h); cbn [Z.b2z]; lia).
      intros id w I. destruct I as [E|[E|[E|[E|[E|[E|[E|[]]]]]]]]; inversion E; subst id w.
      all: eexists; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|].
      all: cbn [zof]; assumption.
Qed.
Definition observed d st next :=
  exists snap,
    generated_cycle (fst (stimulus (fst st) (snd st) d)) HMapEmpty snap /\
    sfind rem_out (fst snap) = Sret (HMapBits (u (fst next) 32)) /\
    sfind qd_out  (fst snap) = Sret (HMapBits (u (snd next) 32)).
Lemma observed_iff d st next : 0 <= d < 2^32 -> word_state st ->
  (observed d st next <-> next = Divider.step d st).
Proof.
  intros D [R Q]. destruct st as [r q]. cbn [fst snd] in R,Q.
  unfold observed. cbn [fst snd]. set (out := Divider.step d (r,q)).
  split.
  - intros (snap & Cycle & A & B). apply (exact_cycle _ _ _ _ R Q D) in Cycle.
    rewrite Cycle in A,B.
    change (Sret (HMapBits (u (fst out) 32)) = (Sret (HMapBits (u (fst next) 32)) : trsOk State)) in A.
    change (Sret (HMapBits (u (snd out) 32)) = (Sret (HMapBits (u (snd next) 32)) : trsOk State)) in B.
    destruct next, out. inversion A. inversion B. subst. reflexivity.
  - intros ->. exists (solve r q d). split; [apply (exact_cycle _ _ _ _ R Q D); reflexivity|].
    split; reflexivity.
Qed.

(* Two actual div_step instances are cascaded per active CPU edge.
   Accept is the first active edge. Stalls have no arithmetic effect. *)
Fixpoint edges n d (st out : Z*Z) : Prop :=
  match n with
  | O => out = st
  | S m => exists mid after, observed d st mid /\ observed d mid after /\ edges m d after out
  end.
Lemma edges_iff n d st out : 0 <= d < 2^32 -> word_state st ->
  (edges n d st out <-> out = Divider.run n d st).
Proof.
  intros D R. induction n in st,R |- *; [reflexivity|]. cbn [edges Divider.run].
  pose proof (step_closed d st R) as T.
  split.
  - intros (mid & after & A & B & E).
    apply (observed_iff _ _ _ D R) in A. subst mid.
    apply (observed_iff _ _ _ D T) in B. subst after.
    apply (IHn _ (step_closed d _ T)). exact E.
  - intro E. exists (Divider.step d st), (Divider.cycle d st).
    split; [apply (observed_iff _ _ _ D R); reflexivity|].
    split; [apply (observed_iff _ _ _ D T); reflexivity|].
    apply (IHn _ (step_closed d _ T)). exact E.
Qed.
Local Opaque Divider.run Divider.outputs.
Theorem active_edges_refine signed x y :
  0 <= x < 2^32 -> 0 <= y < 2^32 ->
  exists out,
    edges 16 (Divider.mag signed y) (0,Divider.mag signed x) out /\
    (forall other, edges 16 (Divider.mag signed y) (0,Divider.mag signed x) other -> other = out) /\
    Divider.outputs signed x y out = Divider.reference signed x y.
Proof.
  intros X Y.
  pose proof (proj1 (Divider.magnitude signed y Y)) as D.
  assert (R : word_state (0,Divider.mag signed x)).
  { split; [cbn [fst]; lia|exact (proj1 (Divider.magnitude signed x X))]. }
  exists (Divider.run 16 (Divider.mag signed y) (0,Divider.mag signed x)).
  split; [apply (edges_iff _ _ _ _ D R); reflexivity|].
  split.
  - intros other. apply (edges_iff _ _ _ _ D R).
  - change (Divider.compute signed x y = Divider.reference signed x y). exact (Divider.division_refines signed x y X Y).
Qed.
Print Assumptions active_edges_refine.
End NativeDivision.
