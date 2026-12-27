From Coq Require Import List ZArith Bool PeanoNat.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
Local Open Scope Z_scope.

Module SignalIds.
Inductive vid : Set :=
| ptw_access
| perm
| access_type
| eff_priv
| sum
| mxr
| allow
| r
| w
| x
| u
| a
| d
| fail.
(* A checked injective code keeps equality computation small. Signals and
   states still use vid constructors, never these private comparison codes. *)
Definition vid_code (x : vid) : positive := match x with
  | ptw_access => 1%positive
  | perm => 2%positive
  | access_type => 3%positive
  | eff_priv => 4%positive
  | sum => 5%positive
  | mxr => 6%positive
  | allow => 7%positive
  | r => 8%positive
  | w => 9%positive
  | x => 10%positive
  | u => 11%positive
  | a => 12%positive
  | d => 13%positive
  | fail => 14%positive
end.
Definition vid_of_code (vid_key : positive) : option vid := match vid_key with
  | 1%positive => Some ptw_access
  | 2%positive => Some perm
  | 3%positive => Some access_type
  | 4%positive => Some eff_priv
  | 5%positive => Some sum
  | 6%positive => Some mxr
  | 7%positive => Some allow
  | 8%positive => Some r
  | 9%positive => Some w
  | 10%positive => Some x
  | 11%positive => Some u
  | 12%positive => Some a
  | 13%positive => Some d
  | 14%positive => Some fail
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

Notation "'ptw_access'" := SignalIds.ptw_access (in custom ce_top at level 0).
Notation "'sv_statement' s" := s (in custom ce_top at level 100, s custom ce_stmt at level 97).
Notation "'perm'" := SignalIds.perm (in custom ce_expr at level 0).
Notation "'access_type'" := SignalIds.access_type (in custom ce_expr at level 0).
Notation "'eff_priv'" := SignalIds.eff_priv (in custom ce_expr at level 0).
Notation "'sum'" := SignalIds.sum (in custom ce_expr at level 0).
Notation "'mxr'" := SignalIds.mxr (in custom ce_expr at level 0).
Notation "'allow'" := SignalIds.allow (in custom ce_expr at level 0).
Notation "'r'" := SignalIds.r (in custom ce_expr at level 0).
Notation "'w'" := SignalIds.w (in custom ce_expr at level 0).
Notation "'x'" := SignalIds.x (in custom ce_expr at level 0).
Notation "'u'" := SignalIds.u (in custom ce_expr at level 0).
Notation "'a'" := SignalIds.a (in custom ce_expr at level 0).
Notation "'d'" := SignalIds.d (in custom ce_expr at level 0).
Notation "'fail'" := SignalIds.fail (in custom ce_expr at level 0).
