From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import Bus LoadLogic ReadZero Pack Select.

From Huma Require Import HumaDutTrapLogic.

From Huma Require Import HumaDutStqFastTypeTree HumaDutStqFastTypeGate HumaDutStqFastTypePins.
Module CsrPathIqOperandImmBits.
Import StqFastTypeTree StqFastTypeGate.
Fixpoint off (o:Z) g:=
 match g with Loose _=>false |Off _ _=>true| Compare _ c=>negb (o=?c) |Gate _ a _=>off o a end.
Fixpoint blank o b v:=
 match v with Blank _ _=>true|Mask _ c g=>negb (Z.testbit c b)||off o g|Union _ a d=>blank o b a&&blank o b d end.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Variable q:link.
Hypothesis Q:atwidth q 43.
Variable z:Z.
Hypothesis Zb:14<=z<=15.
Local Notation B := (PhysicalGuard.read d st).
Lemma low g : control (row_at cells) q g ->
  exists b, B (id (pin g)) b /\ (off (code st q) g=true -> b=false).
Proof.
  induction g as [l|l r|l c|l a A r];cbn [control off pin].
  - intro T. exists (flag st (id l)). split;[exact (tap_bit _ _ H _ _ _ T)|discriminate].
  - intros [R D]. exists false. split;[|auto].
    exact (TrapLogic.band _ _ H _ _ _ _ _ false _ D eq_refl (tap_bit _ _ H _ _ _ R)).
  - intros [C D]. exists (code st q=?c). split;[|apply negb_true_iff].
    rewrite !andb_true_iff, Z.leb_le,Z.ltb_lt in C.
    assert (P:proper 7 (t q 43 11)) by (split;[exact Q|cbn [t offset size];lia]).
    destruct (good_tap d st H 7 _ ltac:(lia) P) as [V E].
    apply (compute _ _ H _ _ _ _ _ _ D). unfold ev,test,RV.resize,RV.cast. cbn [evalExpr sfbits].
    unfold ev in E. rewrite E.
    change (value 1 (Z.land ((Z.b2z ((code st q mod 2^7) =? (c mod 2^7)) mod 2) mod 2) 1)=value 1 (Z.b2z (code st q=?c))).
    fold (code st q) in V.
    rewrite (Z.mod_small _ _ V), (Z.mod_small c (2^7) ltac:(lia )). destruct (code st q=?c);reflexivity.
  - intros [_ [T [R D]]]. destruct (A T) as [a0 [X Y]].
    destruct (good_tap d st H 1 r ltac:(lia) R) as [V E].
    destruct (bool1 _ V) as [b F]. rewrite F in E.
    exists (a0 && b). split;[exact (TrapLogic.band _ _ H _ _ _ _ _ _ _ D X E)|].
    intro S. now rewrite (Y S).
Qed.
Definition clear l := exists a, good d st 22 (op l) a /\ Z.testbit a z=false.
Lemma masked l c g : (negb (Z.testbit c z) || off (code st q) g)=true ->
  control (row_at cells) q g ->
  drives l 22 (band (RV.lit 22 c) (spread (op (pin g)))) -> clear l.
Proof.
  intros R T D. destruct (low _ T) as [b [A F]].
  assert (E:ev d st (spread (op (pin g))) = value 22 (if b then Z.ones 22 else 0)).
  { unfold ev,spread,op,node,join,RV.cast. cbn [evalExpr sfbits].
    unfold PhysicalGuard.read in A. rewrite A. destruct b;reflexivity. }
  exists (if b then c mod 2^22 else 0). split.
  - split;[destruct b;[apply Z.mod_pos_bound;lia|lia]|].
    apply (compute _ _ H _ _ _ _ _ _ D).
    apply Pack.resize_same;[lia|destruct b;[apply Z.mod_pos_bound;lia|lia]|].
    unfold ev,band. cbn [evalExpr]. unfold ev in E. rewrite E.
    destruct b.
    + change (value 22 (Z.land (c mod 2^22 mod 2^22) (Z.ones 22))=value 22 (c mod 2^22)).
      rewrite Z.land_ones,!Z.mod_mod by lia. reflexivity.
    + change (value 22 (Z.land (c mod 2^22 mod 2^22) 0)=value 22 0). now rewrite Z.land_0_r.
  - destruct b;[|apply Z.bits_0]. rewrite Z.mod_pow2_bits_low by lia.
    destruct (Z.testbit c z);[discriminate (F R)|reflexivity].
Qed.
Lemma vector v : tree (row_at cells) q v -> blank (code st q) z v=true -> clear (root v).
Proof.
  induction v as [l c|l c g|l a A b D];cbn [tree root blank].
  - intros T _. exists 0. split;[|apply Z.bits_0]. split;[lia|].
    apply (compute _ _ H _ _ _ _ _ _ T).
    apply Pack.resize_same;[lia|lia|]. unfold ev,band. cbn [evalExpr].
    change (value 22 (Z.land (c mod 2^22 mod 2^22) 0)=value 22 0). now rewrite Z.land_0_r.
  - intros [_ [_ [T X]]] R. exact (masked _ _ _ R T X).
  - intros [X [Y T]] B0. apply andb_prop in B0 as [I L]. destruct (A X I) as [x [[P U] F]]. destruct (D Y L) as [y [[R V] J]].
    exists (Z.lor x y mod 2^22). split.
    + split;[apply Z.mod_pos_bound;lia|].
      apply (compute _ _ H _ _ _ _ _ _ T).
      unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in U,V. rewrite U,V.
      change (value 22 (Z.land (Z.lor (x mod 2^22 mod 2^22) (y mod 2^22 mod 2^22) mod 2^22 mod 2^22) (Z.ones 22))=
        value 22 (Z.lor x y mod 2^22)).
      now rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ P),(Z.mod_small _ _ R) by lia.
    + rewrite Z.mod_pow2_bits_low,Z.lor_spec,F,J by lia. reflexivity.
Qed.
End Circuit.
Lemma pins i:(i<8)%nat ->
 let v:=bits (StqFastTypePins.port i) in
 blank 23 15 v && blank 23 14 v && blank 19 14 v && blank 55 14 v=true.
Proof. intro I. do 8 (destruct i;[vm_compute;reflexivity|]);lia. Qed.
End CsrPathIqOperandImmBits.
