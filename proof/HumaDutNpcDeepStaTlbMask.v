From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

Import Bus Select.
From Huma Require Import HumaDutFtqPcIndex.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtqLogic.
Import MatchFtqBus.
From Huma Require Import HumaDutPtwNextDMask.
Module NpcDeepStaTlbMask.
Import PtwDMask.
Definition start q := (63-q)*60.
Definition mask st := word st 90026.
Definition ones := VExprCond (node 90024) (RV.lit 60 (2^60-1)) (RV.lit 60 0).
Definition place := VExprBinOp VBinShl (RV.cast 3840 (node 90025))
  (VExprBinOp VBinMul (low 90021 6) (RV.num 60)).
Lemma extra:
 row_at cells 104 722 = Some (assignment 90025 60 ones) /\
 row_at cells 108 101 = Some (assignment 90026 3840 place).
Proof. vm_compute;repeat split. Qed.
Section Check.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation E := (ev d st).
Lemma shifted q : 0<=q<64 ->
  E (low 90021 6) = value 6 (63-q) -> rd d st 90025 = value 60 (2^60-1) ->
  good d st 3840 place (Z.shiftl (Z.ones 60) (start q)).
Proof.
  intros Q A B. unfold start. split.
  - rewrite Z.ones_equiv,Z.shiftl_mul_pow2 by lia.
    assert (0<2^((63-q)*60)) by (apply Z.pow_pos_nonneg;lia).
    split;[apply Z.mul_nonneg_nonneg;lia|].
    apply Z.lt_le_trans with (m:=2^(60+(63-q)*60)).
    + rewrite Z.pow_add_r by lia. apply Z.mul_lt_mono_pos_r;lia.
    + apply Z.pow_le_mono_r;lia.
  - unfold ev,place,RV.cast,node in *. cbn [evalExpr sfbits]. rewrite A. unfold rd in B. rewrite B.
    change (value 3840 (Z.shiftl ((2^60-1) mod 2^3840)
       ((((63-q) mod 2^6)*60) mod 2^32)) =
       value 3840 (Z.shiftl (Z.ones 60) ((63-q)*60))).
    rewrite (Z.mod_small (63-q) (2^6) ltac:(lia)),(Z.mod_small ((63-q)*60) (2^32) ltac:(lia)).
    rewrite (Z.mod_small (2^60-1) (2^3840));[reflexivity|].
    split;[lia|]. apply Z.lt_le_trans with (m:=2^60);[lia|apply Z.pow_le_mono_r;lia].
Qed.
Theorem shape : 0<=tail st<64 /\ mask st = Z.shiftl (Z.ones 60) (start (tail st)).
Proof.
  destruct PtwDMask.cert as (T&I&A&B&C&_). destruct extra as [D F].
  destruct (good_tap d st H 6 (Tap 236229 6 None 849 257) ltac:(lia) (conj T eq_refl)) as [X R].
  change (0<=tail st<64) in X. change (rd d st 236229 = value 6 (tail st)) in R.
  split;[exact X|]. pose proof (compute _ _ H _ _ _ _ _ _ I (PtwDMask.inv _ _ _ X R)) as K.
  destruct (valid d st 90021 6 (tail st) (or_intror eq_refl) X K) as [L [_ G]].
  pose proof (compute _ _ H _ _ _ _ _ _ A G) as U.
  pose proof (compute _ _ H _ _ _ _ _ _ B (PtwDMask.negative _ _ _ X K)) as V.
  assert (J:E (RV.resize 1 gate) = value 1 1).
  { unfold ev,gate,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in U,V. rewrite U,V. reflexivity. }
  pose proof (compute _ _ H _ _ _ _ _ _ C J) as Y.
  assert (M:E (RV.resize 60 ones) = value 60 (2^60-1)).
  { unfold ev,ones,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in Y. rewrite Y. reflexivity. }
  pose proof (compute _ _ H _ _ _ _ _ _ D M) as Z.
  exact (same _ _ _ _ _ (wiring _ _ H _ _ _ _ _ _ F ltac:(lia) (shifted _ X L Z))).
Qed.
End Check.
End NpcDeepStaTlbMask.
