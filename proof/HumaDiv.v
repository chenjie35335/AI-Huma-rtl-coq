(* rv32-legacy b5a3b52 div_step.sv and div_core.sv, XLEN=32, LAT=16,
   is_word=0. Local arithmetic contract, independent of ROB scheduling. *)
From Stdlib Require Import ZArith Bool Lia.
Local Open Scope Z_scope.
Module Divider.
Definition radix := 4294967296.
Definition high := 2147483648.
Definition step (d : Z) (st : Z * Z) :=
  let '(r,qd) := st in
  let u := 2*r + qd/high in
  let f := if d <=? u then 1 else 0 in
  ((u - d*f) mod radix, 2*(qd mod high) + f).

(* p is the capacity of the accumulated quotient and L the capacity of
   the unprocessed suffix z. For d=0 every fit succeeds, so q=p-1. *)
Definition inv x d L (st : Z * Z) :=
  exists p q z r,
    0 < p /\ 0 < L /\ p * L = radix /\
    0 <= q < p /\ 0 <= z < L /\ 0 <= r < p /\
    x = (d*q+r)*L + z /\ st = (r, z*p+q) /\
    ((d = 0 /\ q = p-1) \/ (0 < d /\ r < d)).

Lemma initial x d : 0 <= x < radix -> 0 <= d -> inv x d radix (0,x).
Proof.
  intros X D. exists 1,0,x,0. unfold radix in *. repeat split; try lia.
  - f_equal. lia.
Qed.

Lemma preserve x d L st :
  inv x d (2*L) st -> inv x d L (step d st).
Proof.
  intros (p & q & z & r & Hp & HL & Cap & Hq & Hz & Hr & X & -> & Cases).
  assert (Half : L*p = high) by (unfold high, radix in *; nia).
  set (b := if L <=? z then 1 else 0).
  assert (Bit : 0 <= b <= 1 /\ 0 <= z-b*L < L).
  { unfold b. destruct (L <=? z) eqn:E; apply Z.leb_le in E || apply Z.leb_gt in E; lia. }
  set (w := (z-b*L)*p+q).
  assert (W : 0 <= w < high) by (unfold w; nia).
  assert (Pack : z*p+q = high*b+w).
  { unfold w. rewrite <- Half. ring. }
  unfold step. rewrite <- (Z.div_unique_pos _ _ _ _ W Pack), <- (Z.mod_unique_pos _ _ _ _ W Pack).
  set (f := if d <=? 2*r+b then 1 else 0).
  assert (Fit : 0 <= f <= 1 /\ 0 <= 2*r+b-d*f < 2*p /\
          ((d = 0 /\ 2*q+f = 2*p-1) \/ (0 < d /\ 2*r+b-d*f < d))).
  { unfold f. destruct (d <=? 2*r+b) eqn:E; apply Z.leb_le in E || apply Z.leb_gt in E;
      destruct Cases as [[D Q]|[D R]]; repeat split; try lia. }
  assert (Size : 2*p <= radix) by nia.
  rewrite Z.mod_small by lia.
  exists (2*p),(2*q+f),(z-b*L),(2*r+b-d*f).
  repeat split; try lia.
  - unfold w. f_equal. ring.
Qed.

Definition cycle d st := step d (step d st).
Fixpoint run n d st := match n with
| O => st
| S m => run m d (cycle d st)
end.
Fixpoint cap (n : nat) := match n with
| O => 1
| S m => 2*(2*cap m)
end.

Lemma remaining n x d st : inv x d (cap n) st ->
  inv x d 1 (run n d st).
Proof.
  induction n in st |- *; intro H; [exact H|].
  apply IHn. apply preserve, preserve. exact H.
Qed.

Definition unsigned x d :=
  if d =? 0 then (x,radix-1) else (x mod d,x/d).

Theorem restoring32 x d : 0 <= x < radix -> 0 <= d < radix ->
  run 16 d (0,x) = unsigned x d.
Proof.
  intros X D.
  destruct (remaining 16 x d (0,x) (initial x d X (proj1 D)))
    as (p & q & z & r & Hp & _ & Cap & Hq & Hz & Hr & Eq & St & Case).
  rewrite St. replace z with 0 by lia. rewrite Z.mul_0_l,Z.add_0_l.
  unfold unsigned. destruct (d =? 0) eqn:E.
  - apply Z.eqb_eq in E. f_equal; nia.
  - apply Z.eqb_neq in E. f_equal.
    + apply Z.mod_unique_pos with q; lia.
    + apply Z.div_unique_pos with r; lia.
Qed.

Definition neg signed x := signed && (high <=? x).
Definition mag signed x := if neg signed x then (0-x) mod radix else x.
Definition number signed x := if neg signed x then x-radix else x.
Definition fix_sign (n : bool) x := if n then (0-x) mod radix else x mod radix.
Definition outputs signed x y (state : Z*Z) :=
  let '(r,q) := state in
  (fix_sign (neg signed x) r,
   fix_sign (xorb (neg signed x) (neg signed y) && negb (y =? 0)) q).
Definition compute signed x y :=
  outputs signed x y (run 16 (mag signed y) (0,mag signed x)).

Lemma magnitude signed x : 0 <= x < radix ->
  0 <= mag signed x < radix /\
  number signed x = (if neg signed x then - mag signed x else mag signed x) /\
  (mag signed x = 0 <-> x = 0) /\
  fix_sign (neg signed x) (mag signed x) = x.
Proof.
  intros X. unfold mag, number, fix_sign.
  destruct (neg signed x) eqn:E.
  - unfold neg in E. apply andb_true_iff in E as [_ E]. apply Z.leb_le in E.
    assert (M : (0-x) mod radix = radix-x).
    { symmetry. apply Z.mod_unique_pos with (-1). unfold high,radix in *; lia. lia. }
    rewrite M. repeat split; try (unfold high,radix in *; lia).
    symmetry. apply Z.mod_unique_pos with (-1); lia.
  - rewrite Z.mod_small by lia. tauto.
Qed.

(* Quotient and remainder in M.scala use truncation toward zero. The
   33rd signed quotient bit is discarded by the RV32 result slice. *)
Definition reference signed x y :=
  if y =? 0 then (x,radix-1)
  else let a := number signed x in let b := number signed y in
    (Z.rem a b mod radix, (a ÷ b) mod radix).

Lemma signs (na nb : bool) a b : 0 <= a -> 0 < b ->
  let x := if na then -a else a in let y := if nb then -b else b in
  (fix_sign na (a mod b), fix_sign (xorb na nb) (a/b)) =
  (Z.rem x y mod radix, (x ÷ y) mod radix).
Proof.
  intros A B. destruct na,nb; unfold fix_sign; cbn [xorb];
    rewrite ?Z.rem_opp_l, ?Z.quot_opp_l, ?Z.rem_opp_r, ?Z.quot_opp_r,
            ?Z.opp_involutive, Z.quot_div_nonneg, Z.rem_mod_nonneg by lia;
    reflexivity.
Qed.

Theorem division_refines signed x y : 0 <= x < radix -> 0 <= y < radix ->
  compute signed x y = reference signed x y.
Proof.
  intros X Y.
  destruct (magnitude signed x X) as [A [Nx [Ax Fx]]].
  destruct (magnitude signed y Y) as [B [Ny [By Fy]]].
  unfold compute. rewrite restoring32 by assumption.
  unfold unsigned, reference.
  destruct (y =? 0) eqn:E.
  - rewrite (proj2 By (proj1 (Z.eqb_eq _ _) E)).
    unfold outputs. rewrite E, Z.eqb_refl. cbn [negb]. rewrite andb_false_r, Fx. reflexivity.
  - assert (NZ : (mag signed y =? 0) = false).
    { apply Z.eqb_neq. apply Z.eqb_neq in E. tauto. }
    rewrite NZ. unfold outputs. rewrite E. cbn [negb]. rewrite andb_true_r, Nx, Ny.
    apply signs; [lia|apply Z.eqb_neq in NZ; lia].
Qed.

Corollary division_zero signed x : 0 <= x < radix ->
  compute signed x 0 = (x,4294967295).
Proof. intro H. rewrite division_refines by (unfold radix in *; lia). reflexivity. Qed.

Corollary division_overflow : compute true high (radix-1) = (0,high).
Proof. rewrite division_refines by (unfold radix, high; lia). reflexivity. Qed.
End Divider.
Print Assumptions Divider.division_refines.
