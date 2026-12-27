From Coq Require Import List ZArith Bool PeanoNat.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
Local Open Scope Z_scope.

Module SignalIds.
Inductive vid : Set :=
| ptw_walk_pte
| pte
| level
| fault
| pointer
| leaf
| ppn
| perm
| pte_w
| v
| r
| w
| x
| rsvd_hi
| reserved
| is_leaf_enc
| misaligned.
(* A checked injective code keeps equality computation small. Signals and
   states still use vid constructors, never these private comparison codes. *)
Definition vid_code (x : vid) : positive := match x with
  | ptw_walk_pte => 1%positive
  | pte => 2%positive
  | level => 3%positive
  | fault => 4%positive
  | pointer => 5%positive
  | leaf => 6%positive
  | ppn => 7%positive
  | perm => 8%positive
  | pte_w => 9%positive
  | v => 10%positive
  | r => 11%positive
  | w => 12%positive
  | x => 13%positive
  | rsvd_hi => 14%positive
  | reserved => 15%positive
  | is_leaf_enc => 16%positive
  | misaligned => 17%positive
end.
Definition vid_of_code (vid_key : positive) : option vid := match vid_key with
  | 1%positive => Some ptw_walk_pte
  | 2%positive => Some pte
  | 3%positive => Some level
  | 4%positive => Some fault
  | 5%positive => Some pointer
  | 6%positive => Some leaf
  | 7%positive => Some ppn
  | 8%positive => Some perm
  | 9%positive => Some pte_w
  | 10%positive => Some v
  | 11%positive => Some r
  | 12%positive => Some w
  | 13%positive => Some x
  | 14%positive => Some rsvd_hi
  | 15%positive => Some reserved
  | 16%positive => Some is_leaf_enc
  | 17%positive => Some misaligned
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

Notation "'ptw_walk_pte'" := SignalIds.ptw_walk_pte (in custom ce_top at level 0).
Notation "'sv_statement' s" := s (in custom ce_top at level 100, s custom ce_stmt at level 97).
Notation "'pte'" := SignalIds.pte (in custom ce_expr at level 0).
Notation "'level'" := SignalIds.level (in custom ce_expr at level 0).
Notation "'fault'" := SignalIds.fault (in custom ce_expr at level 0).
Notation "'pointer'" := SignalIds.pointer (in custom ce_expr at level 0).
Notation "'leaf'" := SignalIds.leaf (in custom ce_expr at level 0).
Notation "'ppn'" := SignalIds.ppn (in custom ce_expr at level 0).
Notation "'perm'" := SignalIds.perm (in custom ce_expr at level 0).
Notation "'pte_w'" := SignalIds.pte_w (in custom ce_expr at level 0).
Notation "'v'" := SignalIds.v (in custom ce_expr at level 0).
Notation "'r'" := SignalIds.r (in custom ce_expr at level 0).
Notation "'w'" := SignalIds.w (in custom ce_expr at level 0).
Notation "'x'" := SignalIds.x (in custom ce_expr at level 0).
Notation "'rsvd_hi'" := SignalIds.rsvd_hi (in custom ce_expr at level 0).
Notation "'reserved'" := SignalIds.reserved (in custom ce_expr at level 0).
Notation "'is_leaf_enc'" := SignalIds.is_leaf_enc (in custom ce_expr at level 0).
Notation "'misaligned'" := SignalIds.misaligned (in custom ce_expr at level 0).
