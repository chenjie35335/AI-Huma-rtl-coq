From Coq Require Import List ZArith Bool PeanoNat.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
Local Open Scope Z_scope.

Module SignalIds.
Inductive vid : Set :=
| ttg_first_set
| req
| onehot
| any.
(* A checked injective code keeps equality computation small. Signals and
   states still use vid constructors, never these private comparison codes. *)
Definition vid_code (x : vid) : positive := match x with
  | ttg_first_set => 1%positive
  | req => 2%positive
  | onehot => 3%positive
  | any => 4%positive
end.
Definition vid_of_code (x : positive) : option vid := match x with
  | 1%positive => Some ttg_first_set
  | 2%positive => Some req
  | 3%positive => Some onehot
  | 4%positive => Some any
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

Notation "'ttg_first_set'" := SignalIds.ttg_first_set (in custom ce_top at level 0).
Notation "'sv_statement' s" := s (in custom ce_top at level 100, s custom ce_stmt at level 97).
Notation "'req'" := SignalIds.req (in custom ce_expr at level 0).
Notation "'onehot'" := SignalIds.onehot (in custom ce_expr at level 0).
Notation "'any'" := SignalIds.any (in custom ce_expr at level 0).
