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
From Huma Require Import HumaStoreChecker HumaCsrChecker.
Import LoadLogic CsrCommands BankRef BankPins Bus.
Local Open Scope Z_scope.
Module CsrNormalData.
Definition prior st := bitSlice (word st 72564) 0 32.
Definition arg st := word st 215200.
Definition imm st := word st 210259.
Definition modify st :=
  if clears_i st then Z.land (prior st) (inv32 (imm st)) else
  if modifies st 24691 then Z.lor (prior st) (imm st) else
  if writes_i st then imm st else
  if modifies st 12403 then Z.land (prior st) (inv32 (arg st)) else
  if modifies st 8307 then Z.lor (prior st) (arg st) else arg st.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st 32).
Lemma set_bits a b x y :
  G a x -> G b y -> G (VExprBinOp VBinBOr a b) (Z.lor x y).
Proof.
  intros [X A] [Y B]. split.
  - exact (HumaStoreChecker.bitwise_bounded Z.lor orb x y 32 Z.lor_spec eq_refl ltac:(lia) X Y).
  - unfold ev in *. cbn [evalExpr]. rewrite A,B.
    change (value 32 (Z.lor ((x mod 2^32) mod 2^32) ((y mod 2^32) mod 2^32)) = value 32 (Z.lor x y)).
    rewrite !Z.mod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y) by lia. reflexivity.
Qed.
Lemma clear_bits a b x y :
  G a x -> G b y -> G (VExprBinOp VBinBAnd a b) (Z.land x y).
Proof.
  intros [X A] [Y B]. split.
  - exact (HumaStoreChecker.bitwise_bounded Z.land andb x y 32 Z.land_spec eq_refl ltac:(lia) X Y).
  - unfold ev in *. cbn [evalExpr]. rewrite A,B.
    change (value 32 (Z.land ((x mod 2^32) mod 2^32) ((y mod 2^32) mod 2^32)) = value 32 (Z.land x y)).
    rewrite !Z.mod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y) by lia. reflexivity.
Qed.
Lemma invert a x : G a x -> G (VExprUniOp VUniNeg (RV.resize 32 a)) (inv32 x).
Proof.
  intros [X A]. split;[unfold inv32;lia|].
  unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in A. rewrite A.
  change (value 32 (4294967295-Z.land ((x mod 2^32) mod 2^32) (Z.ones 32)) = value 32 (inv32 x)).
  rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ X) by lia. reflexivity.
Qed.
Lemma wiring32 k p n a x : G a x ->
  row_at cells p n = Some (assignment k 32 a) -> G (node k) x.
Proof. intros [R E] T. exact (CsrWrite.drive d st H _ _ _ _ _ T R E). Qed.
Definition src := tap_expr 32 (Tap 72564 64 (Some 0) 820 195).
Lemma source : G src (prior st).
Proof.
  exact (good_tap _ _ H 32 (Tap 72564 64 (Some 0) 820 195) ltac:(lia)
    ltac:(vm_compute;repeat constructor;discriminate)).
Qed.
Lemma form :
  word st 72787 = Z.lor (prior st) (arg st) /\
  word st 72736 = Z.land (prior st) (inv32 (arg st)) /\
  word st 72652 = Z.lor (prior st) (imm st) /\
  word st 72602 = Z.land (prior st) (inv32 (imm st)).
Proof.
  pose proof (good_tap _ _ H 32 (Tap 215200 32 None 826 228) ltac:(lia) ltac:(vm_compute;auto)) as R.
  change (G (node 215200) (arg st)) in R.
  pose proof (CsrCommands.immediate _ _ H) as I.
  pose proof (wiring32 72723 826 311 _ _ (invert _ _ R) ltac:(vm_compute;reflexivity)) as NR.
  pose proof (wiring32 72589 431 444 _ _ (invert _ _ I) ltac:(vm_compute;reflexivity)) as NI.
  repeat split.
  - exact (CsrWrite.same d st _ _ (wiring32 72787 826 312 _ _ (set_bits _ _ _ _ source R) ltac:(vm_compute;reflexivity))).
  - exact (CsrWrite.same d st _ _ (wiring32 72736 826 441 _ _ (clear_bits _ _ _ _ source NR) ltac:(vm_compute;reflexivity))).
  - exact (CsrWrite.same d st _ _ (wiring32 72652 820 347 _ _ (set_bits _ _ _ _ source I) ltac:(vm_compute;reflexivity))).
  - exact (CsrWrite.same d st _ _ (wiring32 72602 820 346 _ _ (clear_bits _ _ _ _ source NI) ltac:(vm_compute;reflexivity))).
Qed.
Lemma plain : BankRef.candidate st (operands BankPins.csr34) = modify st.
Proof.
  destruct form as (A & B & C & D). unfold modify. rewrite <- A,<-B,<-C,<-D. reflexivity.
Qed.
End Circuit.
End CsrNormalData.
