From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import Bus ReadZero.

From Huma Require Import HumaDutWbRobMask.

From Huma Require Import HumaDutGprPermitPins.
Import WbRobMask GprPermitFast.
From Huma Require Import HumaDutStqFastTypeQBStdBus.

Module B165 := StqFastTypeQBStdBus.
From Huma Require Import HumaDutStqFastTypeQBStdSlots.
Module StqFastTypeQBStdCond.
Definition wired (f:lookup_fn) l a b c :=
 match f (ReadZero.page l) (idx l) with
 | Some (RV.Eqn k w false None (VExprBinOp VBinBAnd (VExprCast n (VExprCond x y z)) m)) =>
    (k=?id l) && (w=?165) && same n (RV.num 165) && same m (RV.lit 165 (2^165-1)) &&
     same x a && same y b && same z c
 | _=>false end.
Lemma mux ps l a b c : wired (cache ps) l a b c=true ->
 drives l 165 (VExprCond a b c).
Proof.
 unfold wired,drives. rewrite cache_ok.
 destruct (row_at _ _ _) as [[k w [] [u|] e]|];try discriminate.
 destruct e;try discriminate. repeat match goal with
 | |- context [match ?x with _=>_ end] => is_var x;destruct x;try discriminate
 end.
 rewrite !andb_true_iff,!Z.eqb_eq. intros [[[[[[-> ->] A] B] C] D] E].
 now rewrite (same_ok _ _ A),(same_ok _ _ B),(same_ok _ _ C),(same_ok _ _ D),(same_ok _ _ E).
Qed.
Definition ff_b (f:lookup_fn) l m :=
 match f (ReadZero.page l) (idx l) with
 | Some (RV.Eqn k w true None e) =>
    (k=?id l) && (w=?1) && same e (RV.resize 1 (tap_expr 1 (t m 165 127)))
 | _=>false end.
Lemma ff_ok ps l m : ff_b (cache ps) l m=true ->
 row_at cells (ReadZero.page l) (idx l)=Some (RV.Eqn (id l) 1 true None
  (RV.resize 1 (tap_expr 1 (t m 165 127)))).
Proof.
 unfold ff_b. rewrite cache_ok. destruct (row_at _ _ _) as [[k w [] [u|] e]|];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] A]. now rewrite (same_ok _ _ A).
Qed.
Record stage := Stage { enable:link; result:link; flags:link; dst:link }.
Definition bus a :=
 B165.Cat (B165.Wire 95 (t (result a) 165 70))
   (B165.Cat (B165.Wire 32 (Tap (id (flags a)) 32 None (ReadZero.page (flags a)) (idx (flags a))))
     (B165.Wire 38 (t (result a) 165 0))).
End StqFastTypeQBStdCond.
