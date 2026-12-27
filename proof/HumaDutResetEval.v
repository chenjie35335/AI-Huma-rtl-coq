From Coq Require Import List ZArith Bool Lia PrimString.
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
From coqutil.Z Require Import BitOps.
Local Open Scope Z_scope.
From Huma Require Import HumaDutExDivZero HumaDutExDivShape.
From Huma Require Import HumaDutResetZero.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Module ResetEval.
Import Frame NativeStore ResetZero ExDivZero Bus.
Definition zero (z:SZ):=zof z=0 /\ snof z=false.
Definition valid st t:=forall k, marked t k=true -> word st k=0.
Lemma norm z:zero z-> szNorm z=0 /\ szNormZ z=0.
Proof.
 destruct z as [a w b]. intros [V N]. cbn in *. subst a b. unfold szNorm,szNormZ. cbn [zof szof snof].
 destruct (2^w);split;reflexivity.
Qed.
Lemma nilmod k:0 mod k=0.
Proof. destruct k;reflexivity. Qed.
Lemma cast w x : zero x -> zero (szCastV w x).
Proof.
 intro X. unfold szCastV. destruct (zof w=?szof x);[exact X|].
 unfold szCast'. destruct (szof x<=?zof w).
 - exact (conj (proj1 (norm x X)) (proj2 X)).
 - unfold szLsb,zero. cbn [zof szof snof]. rewrite (proj1 X),nilmod. exact (conj eq_refl (proj2 X)).
Qed.
Lemma bin op (p q ne:bool) x y :
 (p=true -> zero x) -> (q=true -> zero y) -> (ne=true -> szNorm y<>0) ->
 binary op p q ne=true -> zero (binOpFunc op x y).
Proof.
 intros A B N C. destruct op;cbn [binary] in C;try discriminate.
 all: destruct p,q,ne;cbn in C;try discriminate;
   try specialize (A eq_refl);try specialize (B eq_refl);try specialize (N eq_refl);
   try pose proof (norm _ A) as [X X'];try pose proof (norm _ B) as [Y Y'];
   unfold zero;split. all:try reflexivity.
 all: cbv beta iota zeta delta [binOpFunc sz_b_eq sz_b_lor sz_b_land sz_b_or sz_b_and sz_b_shl sz_b_shr SZ_sz_ops
       szBEq szBLOr szBLAnd szBOr szBAnd szBShl szBShr zof];
   unfold szEquiv,szIsZero;rewrite ?X,?Y,?X',?Y',?nilmod,?Z.land_0_l,?Z.land_0_r,?Z.shiftr_0_l,?Z.shiftl_0_l;
   try reflexivity.
 all: try congruence. all: try (rewrite andb_false_r;reflexivity). all: rewrite (proj2 (Z.eqb_neq _ _) (not_eq_sym N));reflexivity.
Qed.
Lemma nonzero d st e v : ev d st e=Sret (HMapBits v) -> nz e=true -> szNorm v<>0.
Proof.
 unfold nz. destruct (ExDivShape.literal e) as [[w z]|] eqn:E;[|discriminate].
 rewrite (ExDivShape.lit_ok _ _ _ E).
 intro V. change (Sret (HMapBits (Build_SZ z w false))= (Sret (HMapBits v):trsOk State)) in V.
 injection V as <-. intros N. apply negb_true_iff in N. exact (proj1 (Z.eqb_neq _ _) N).
Qed.
Section Circuit.
Variables (d st:State) (m:store) (t:Unique.trie) (rst b:bool).
Hypotheses (H:observed d st) (C:consistent m) (F:valid st t)
 (R:rd d st 2=value 1 (Z.b2z b)) (B:rst=true -> b=false).
Lemma eval e p : ResetZero.clear m t rst e=Some p ->
 exists z, ev d st e=Sret (HMapBits z) /\ (p=true -> zero z).
Proof.
 revert e p. fix IH 1. intros e p E.
 destruct e as [lit|k| |a b0|a b0 c| | | | | |f xs|a b0|op a| |op a b0|a b0 c|];
   cbn [ResetZero.clear] in E;try discriminate.
 - destruct (ExDivShape.literal _) as [[w y]|] eqn:L;[|discriminate].
   rewrite (ExDivShape.lit_ok _ _ _ L). injection E as <-.
   exists (Build_SZ y w false). split;[reflexivity|]. intro Y. apply Z.eqb_eq in Y. subst y. split;reflexivity.
 - destruct (k=?2) eqn:K.
   + apply Z.eqb_eq in K. subst k. injection E as <-. exists (Build_SZ (Z.b2z b) 1 false).
     split;[exact R|intro T;rewrite (B T);split;reflexivity].
   + destruct (get m k) as [[[i n] [j w clk [a|] x]]|] eqn:V;try discriminate.
     injection E as <-. destruct (C _ _ _ _ V) as [Row Eq]. cbn [RV.lhs] in Eq. subst j.
     destruct (Frame.lookup _ _ H _ _ _ Row) as [D [v [_ Y]]].
     exists (Build_SZ v w false). split.
     * change (rd d st k=value w v). rewrite Frame.read_eq by exact D. exact Y.
     * intro A. pose proof (F k A) as Z. unfold word in Z. cbn [RV.lhs RV.width] in Y. rewrite Y in Z.
       exact (conj Z eq_refl).
 - destruct (ResetZero.clear m t rst a) as [u|] eqn:A;[|discriminate].
   destruct (ResetZero.clear m t rst b0) as [v|] eqn:Y;[|discriminate].
   destruct (ResetZero.clear m t rst c) as [w|] eqn:Z;[|discriminate]. injection E as <-.
   destruct (IH _ _ A) as [x [U X]]. destruct (IH _ _ Y) as [y [V _]]. destruct (IH _ _ Z) as [z [W _]].
   unfold ev in *. cbn [evalExpr]. rewrite U,V,W.
   exists (szRange x (szNorm y) (szNorm z)). split;[reflexivity|].
   intro Q. unfold szRange,zero. cbn [zof snof]. rewrite (proj1 (norm _ (X Q))). unfold bitSlice.
   rewrite Z.shiftr_0_l,Z.land_0_l. auto.
 - destruct (ResetZero.clear m t rst a) as [u|] eqn:A;[|discriminate].
   destruct (ResetZero.clear m t rst b0) as [v|] eqn:Y;[|discriminate]. injection E as <-.
   destruct (IH _ _ A) as [x [U _]]. destruct (IH _ _ Y) as [y [V X]].
   unfold ev in *. cbn [evalExpr]. rewrite U,V.
   exists (szCastV x y). split;[reflexivity|intros T;now apply cast,X].
 - destruct op;try discriminate. destruct (IH _ _ E) as [x [U X]].
   unfold ev in *. cbn [evalExpr]. rewrite U.
   exists (szUOr x). split;[reflexivity|]. intro Q. unfold szUOr,szIsZero.
   rewrite (proj1 (norm _ (X Q))). split;reflexivity.
 - destruct (ResetZero.clear m t rst a) as [u|] eqn:A;[|discriminate].
   destruct (ResetZero.clear m t rst b0) as [v|] eqn:Y;[|discriminate]. injection E as <-.
   destruct (IH _ _ A) as [x [U X]]. destruct (IH _ _ Y) as [y [V G]].
   exists (binOpFunc op x y). split.
   + unfold ev in *. cbn [evalExpr]. rewrite U,V. reflexivity.
   + exact (bin _ _ _ _ _ _ X G (nonzero _ _ _ _ V)).
 - destruct (ResetZero.clear m t rst a) as [u|] eqn:A;[|discriminate].
   destruct (ResetZero.clear m t rst b0) as [v|] eqn:Y;[|discriminate].
   destruct (ResetZero.clear m t rst c) as [w|] eqn:Z;[|discriminate]. injection E as <-.
   destruct (IH _ _ A) as [x [U X]]. destruct (IH _ _ Y) as [y [V G]]. destruct (IH _ _ Z) as [z [W Q]].
   unfold ev in *. cbn [evalExpr]. rewrite U,V,W. exists (if szIsZero x then z else y).
   split;[destruct (szIsZero x) eqn:D;cbn [sfbits hbits sz_is_zero SZ_sz_ops];now rewrite D|].
   intros K. apply andb_true_iff in K as [J W0]. destruct (szIsZero x) eqn:D;[exact (Q W0)|].
   apply orb_true_iff in J as [J|J];[|exact (G J)].
   unfold szIsZero in D. rewrite (proj1 (norm _ (X J))) in D. discriminate.
Qed.
End Circuit.
End ResetEval.
