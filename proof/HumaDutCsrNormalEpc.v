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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutCsrTrace HumaDutCsrRoute HumaDutCsrEvent
  HumaDutCsrSlots0 HumaDutCsrExact HumaDutCsrAlias HumaDutCsrReadonly
  HumaDutCsrWrite HumaDutCsrIrq HumaDutCsrStep HumaDutEdge.
Import CsrRoute PhysicalEvent.
From Huma Require Import HumaDutCsr HumaDutCsrCommands HumaDutLoadCore HumaDutLoadDecode
  HumaDutCsrSlots1 HumaDutCsrSlots2 HumaDutCsrSlots3 HumaDutCsrSlots4.
Import LoadLogic CsrCommands.
From Huma Require Import HumaDutBankRef HumaDutBankPins HumaDutEdgeRetire.
Import BankRef BankPins CsrWrite.
From Huma Require Import HumaDutCsrNormalData HumaDutStatusBits.
Module CsrNormalEpc.
Import CsrNormalData.
Definition part := StatusBits.field.
Definition retain k q x :=
  Z.lor (parts 0 (part q 0 k) (32-k) k) (parts (part x k (32-k)) 0 (32-k) k).
Definition low k q := join 32 k (RV.lit (32-k) 0) (tap_expr k (Tap q 32 (Some 0) 0 0)).
Definition high k x := join 32 k (tap_expr (32-k) (Tap x 32 (Some k) 0 0)) (RV.lit k 0).
Definition high_i k := join 32 5 (RV.lit 27 0)
  (join 5 k (tap_expr (5-k) (Tap 210259 5 (Some k) 0 0)) (RV.lit k 0)).
Lemma range a b k : 0<k<=2 -> 0<=parts a b (32-k) k<2^32.
Proof.
  intro K. pose proof (StatusBits.bound a b (32-k) k ltac:(lia) ltac:(lia)) as X.
  replace (32-k+k) with 32 in X by lia. exact X.
Qed.
Section Circuit.
Variables d st : State.
Hypothesis H : observed d st.
Lemma bottom k q p n : 0<k<=2 -> located p n q 32 ->
  good d st 32 (low k q) (parts 0 (part (word st q) 0 k) (32-k) k).
Proof.
  intros K Q. split.
  - apply range;lia.
  - pose proof (StatusBits.slice_good _ _ H q 0 k _ _ Q ltac:(lia) ltac:(lia) ltac:(lia)) as X.
    pose proof (join_value d st (32-k) k (RV.lit (32-k) 0) (StatusBits.slice q 0 k) 0 _
      ltac:(lia) ltac:(lia) eq_refl (proj2 X)) as Y.
    replace (32-k+k) with 32 in Y by lia. exact Y.
Qed.
Lemma normal k q x p n r j z t m : 0<k<=2 -> located p n q 32 -> located r j x 32 ->
  row_at cells t m = Some (assignment z 32 (VExprBinOp VBinBOr (low k q) (high k x))) ->
  word st z = retain k (word st q) (word st x).
Proof.
  intros K Q X T.
  assert (U:good d st 32 (high k x) (parts (part (word st x) k (32-k)) 0 (32-k) k)).
  { split.
    - apply range;lia.
    - pose proof (StatusBits.slice_good _ _ H x k (32-k) _ _ X ltac:(lia) ltac:(lia) ltac:(lia)) as A.
      pose proof (join_value d st (32-k) k (StatusBits.slice x k (32-k)) (RV.lit k 0) _ 0
        ltac:(lia) ltac:(lia) (proj2 A) eq_refl) as Y.
      replace (32-k+k) with 32 in Y by lia. exact Y. }
  exact (CsrWrite.same _ _ _ _ (wiring32 d st H _ _ _ _ _
    (set_bits d st _ _ _ _ (bottom _ _ _ _ K Q) U) T)).
Qed.
Lemma imm_upper k : 0<k<=2 ->
  good d st 32 (high_i k) (parts (part (imm st) k (32-k)) 0 (32-k) k).
Proof.
  intro K.
  pose proof (good_tap _ _ H (5-k) (Tap 210259 5 (Some k) 427 708) ltac:(lia)
    ltac:(split;[vm_compute;auto|cbn [offset size];lia])) as A.
  pose proof (join_value d st (5-k) k (tap_expr (5-k) (Tap 210259 5 (Some k) 427 708))
    (RV.lit k 0) _ 0 ltac:(lia) ltac:(lia) (proj2 A) eq_refl) as B.
  replace (5-k+k) with 5 in B by lia.
  pose proof (join_value d st 27 5 (RV.lit 27 0) _ 0 _ ltac:(lia) ltac:(lia) eq_refl B) as C.
  change (ev d st (high_i k) = value 32 (parts 0 (parts (part (imm st) k (5-k)) 0 (5-k) k) 27 5)) in C.
  assert (E:parts 0 (parts (part (imm st) k (5-k)) 0 (5-k) k) 27 5 =
     parts (part (imm st) k (32-k)) 0 (32-k) k).
  { pose proof (proj1 (good_tap _ _ H 5 (Tap 210259 5 None 427 708) ltac:(lia) ltac:(vm_compute;auto))) as W.
    change (0 <= imm st < 2^5) in W.
    apply (StatusBits.bounded _ _ (StatusBits.bound _ _ 27 5 ltac:(lia) ltac:(lia))).
    - apply range;lia.
    - intros i I. rewrite StatusBits.part_bit,StatusBits.part_bit with (n:=k) (w:=32-k) by lia.
      destruct (Z.of_nat i <? 5) eqn:M.
      + apply Z.ltb_lt in M. rewrite StatusBits.part_bit by lia.
        destruct (Z.of_nat i <? k) eqn:L;[reflexivity|].
        apply Z.ltb_ge in L. unfold part.
        rewrite !StatusBits.field_bit by lia. reflexivity.
      + apply Z.ltb_ge in M. rewrite Z.bits_0.
        destruct (Z.of_nat i <? k) eqn:L;[apply Z.ltb_lt in L;lia|].
        unfold part. rewrite StatusBits.field_bit by lia.
        rewrite <- (Z.mod_small _ _ W),Z.mod_pow2_bits_high by lia. reflexivity. }
  rewrite <-E. exact (conj (StatusBits.bound _ _ 27 5 ltac:(lia) ltac:(lia)) C).
Qed.
Lemma immediate k q p n z t m : 0<k<=2 -> located p n q 32 ->
  row_at cells t m = Some (assignment z 32 (VExprBinOp VBinBOr (low k q) (high_i k))) ->
  word st z = retain k (word st q) (imm st).
Proof.
  intros K Q T. exact (CsrWrite.same _ _ _ _ (wiring32 d st H _ _ _ _ _
    (set_bits d st _ _ _ _ (bottom _ _ _ _ K Q) (imm_upper _ K)) T)).
Qed.
End Circuit.
End CsrNormalEpc.
