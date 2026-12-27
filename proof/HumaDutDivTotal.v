From Coq Require Import List ZArith Bool Lia PrimString Permutation.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutInitial HumaDutFrame HumaDutEdge HumaDutDivChecks.
Module DivTotal.
Import DivChecks.
Section Stable.
Variables (d s s':State) (t:Unique.trie).
Hypothesis inputs_agree : forall k, Unique.mem k t=true ->
  exists v, Frame.rd d s (Zpos k)=Sret v /\ Frame.rd d s' (Zpos k)=Sret v.
(* A node may denote an array. The expression evaluator applies hbits
   exactly at scalar uses. Neither a width nor a scalar shape is assumed. *)
Lemma eval x : checks t x=true ->
  exists v, Frame.ev d s x=Sret v /\ Frame.ev d s' x=Sret v.
Proof.
  revert x. fix IH 1. intros x C.
  destruct x as [lit|k| |a b|a b c| | | | | |f xs|a b|op a| |op a b|a b c|];
    cbn [checks] in C;try discriminate.
  - eexists;split;reflexivity.
  - destruct k;try discriminate. now apply inputs_agree.
  - apply andb_true_iff in C as [A B].
    destruct (IH _ A) as [u [X Y]]. destruct (IH _ B) as [v [P Q]].
    unfold Frame.ev in *. cbn [evalExpr]. rewrite X,Y,P,Q. eexists;split;reflexivity.
  - rewrite !andb_true_iff in C. destruct C as [[A B] C].
    destruct (IH _ A) as [u [X Y]]. destruct (IH _ B) as [v [P Q]].
    destruct (IH _ C) as [w [M N]].
    unfold Frame.ev in *. cbn [evalExpr]. rewrite X,Y,P,Q,M,N. eexists;split;reflexivity.
  - destruct xs as [|a [|b xs]];try discriminate. destruct (IH _ C) as [u [X Y]].
    unfold Frame.ev in *. destruct f;cbn [evalExpr];rewrite X,Y;eexists;split;reflexivity.
  - apply andb_true_iff in C as [A B].
    destruct (IH _ A) as [u [X Y]]. destruct (IH _ B) as [v [P Q]].
    unfold Frame.ev in *. cbn [evalExpr]. rewrite X,Y,P,Q. eexists;split;reflexivity.
  - destruct (IH _ C) as [u [X Y]].
    unfold Frame.ev in *. cbn [evalExpr]. rewrite X,Y. eexists;split;reflexivity.
  - apply andb_true_iff in C as [A B].
    destruct (IH _ A) as [u [X Y]]. destruct (IH _ B) as [v [P Q]].
    unfold Frame.ev in *. cbn [evalExpr]. rewrite X,Y,P,Q. eexists;split;reflexivity.
  - rewrite !andb_true_iff in C. destruct C as [[A B] C].
    destruct (IH _ A) as [u [X Y]]. destruct (IH _ B) as [v [P Q]].
    destruct (IH _ C) as [w [M N]].
    unfold Frame.ev in *. cbn [evalExpr]. rewrite X,Y,P,Q,M,N. eexists;split;reflexivity.
Qed.
End Stable.
Lemma size_cast w z : szof (szCastV (Build_SZ w 32 false) z)=w.
Proof.
  destruct z as [x n b]. unfold szCastV. cbn [zof szof].
  destruct (w=?n) eqn:K;[symmetry;now apply Z.eqb_eq|].
  unfold szCast'. cbn [szof]. destruct (n <=? w);reflexivity.
Qed.
Lemma resize w z : 0<=w ->
  exists y, 0<=y<2^w /\
   szBAnd (szCastV (Build_SZ w 32 false) z) (Build_SZ (2^w-1) w false) = Build_SZ y w false.
Proof.
  intro W. unfold szBAnd. rewrite size_cast. cbn [szof]. rewrite Z.max_id.
  assert (P:0<2^w) by (apply Z.pow_pos_nonneg;lia).
  assert (M:szNorm (Build_SZ (2^w-1) w false) mod 2^w=Z.ones w).
  { unfold szNorm,szNormZ. cbn [zof szof snof]. rewrite Z.mod_mod,Z.mod_small,Z.ones_equiv by lia. reflexivity. }
  rewrite M,Z.land_ones,Z.mod_mod by lia. eexists. split;[|reflexivity]. now apply Z.mod_pos_bound.
Qed.
Lemma total d s s' t e :
  DutInitial.sized e -> DutEdge.resized e -> checks t (RV.rhs e)=true ->
  (forall k, Unique.mem k t=true ->
   exists v, Frame.rd d s (Zpos k)=Sret v /\ Frame.rd d s' (Zpos k)=Sret v) ->
  exists y, 0<=y<2^RV.width e /\ NS.rhs d s e=Sret (Frame.bits (RV.width e) y) /\
    NS.rhs d s' e=Sret (Frame.bits (RV.width e) y).
Proof.
  intros W [x R] C H. rewrite R in C. cbn [RV.resize RV.cast RV.num RV.lit checks] in C.
  rewrite andb_true_r in C.
  destruct (eval d s s' t H x C) as [v [A B]].
  destruct (resize (RV.width e) (hbits v) W) as [y [Y E]].
  exists y. split;[exact Y|].
  unfold NS.rhs,Frame.ev in *. rewrite R. unfold RV.resize,RV.cast. cbn [evalExpr sfbits].
  rewrite A,B. split;exact (f_equal (fun z => (Sret (HMapBits z) : trsOk State)) E).
Qed.
End DivTotal.
