From Coq Require Import List ZArith Bool PeanoNat.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
Local Open Scope Z_scope.

Module SignalIds.
Inductive vid : Set :=
| div_step
| rem_in
| qd_in
| divisor
| rem_out
| qd_out
| shifted
| fits.
(* A checked injective code keeps equality computation small. Signals and
   states still use vid constructors, never these private comparison codes. *)
Definition vid_code (x : vid) : positive := match x with
  | div_step => 1%positive
  | rem_in => 2%positive
  | qd_in => 3%positive
  | divisor => 4%positive
  | rem_out => 5%positive
  | qd_out => 6%positive
  | shifted => 7%positive
  | fits => 8%positive
end.
Definition vid_of_code (x : positive) : option vid := match x with
  | 1%positive => Some div_step
  | 2%positive => Some rem_in
  | 3%positive => Some qd_in
  | 4%positive => Some divisor
  | 5%positive => Some rem_out
  | 6%positive => Some qd_out
  | 7%positive => Some shifted
  | 8%positive => Some fits
  | _ => None
end.
Lemma vid_code_roundtrip x : vid_of_code (vid_code x) = Some x.
Proof. destruct x; reflexivity. Qed.
Definition vid_eq_dec : forall (x y : vid), {x = y} + {x <> y}.
Proof.
  intros x y. destruct (Pos.eq_dec (vid_code x) (vid_code y)) as [EQ|NE].
  - left. apply (f_equal vid_of_code) in EQ. rewrite !vid_code_roundtrip in EQ. congruence.
  - right. intro EQ. apply NE. now subst.
Defined.
End SignalIds.

#[export] Instance generated_vids : vid_t_c := {| vid_t := SignalIds.vid |}.
#[export] Instance generated_vidops : vid_ops := {| vid_eq_dec := SignalIds.vid_eq_dec |}.
#[export] Existing Instance SZ_sz_ops.
#[export] Existing Instance hmap_array_ops.

Definition generated_expr_id := @VExprId SignalIds.vid.
Coercion generated_expr_id : SignalIds.vid >-> VExpr.

Notation "'div_step'" := SignalIds.div_step (in custom ce_top at level 0).
Notation "'sv_statement' s" := s (in custom ce_top at level 100, s custom ce_stmt at level 97).
Notation "'rem_in'" := SignalIds.rem_in (in custom ce_expr at level 0).
Notation "'qd_in'" := SignalIds.qd_in (in custom ce_expr at level 0).
Notation "'divisor'" := SignalIds.divisor (in custom ce_expr at level 0).
Notation "'rem_out'" := SignalIds.rem_out (in custom ce_expr at level 0).
Notation "'qd_out'" := SignalIds.qd_out (in custom ce_expr at level 0).
Notation "'shifted'" := SignalIds.shifted (in custom ce_expr at level 0).
Notation "'fits'" := SignalIds.fits (in custom ce_expr at level 0).
