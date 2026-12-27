From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutStqPack HumaDutLoadCore.
Import StqPack.
From Huma Require Import HumaDutMatchFtq.
From Huma Require Import HumaDutPclenBank.
Import PclenBank.
Module NpcDeepJalTarget.
Fixpoint reify (e:RV.expr) : tree :=
  match e with
  | VExprId k => Leaf k 32
  | VExprBinOp VBinBOr (VExprBinOp VBinShl (VExprCast _ l) _) r =>
    Cat (reify l) (reify r)
  | _ => Leaf 0 0 end.
Definition array := Eval vm_compute in
  match row_at cells 301 136 with
  | Some (RV.Eqn _ _ _ _ (VExprBinOp VBinBAnd (VExprCast _ (VExprBinOp VBinShr e _)) _)) =>
    reify e
  | _ => Leaf 0 0 end.
Lemma registers : ok array.
Proof. vm_compute. reflexivity. Qed.
Lemma total : size array = 2048.
Proof. reflexivity. Qed.
Definition port k := VExprBinOp VBinShr (expr array) (VExprBinOp VBinMul (low k 6) (RV.num 32)).
Definition start q := (63-q)*32.
Definition item st q := Z.shiftr (pack st array mod 2^2048) (start q) mod 2^32.
Definition key q := PclenBank.key q + 64.
Local Opaque array.
Lemma field q : 0<=q<64 -> at_offset array (start q) = Some (key q,32).
Proof.
  intro Q. assert (A : q = Z.of_nat (Z.to_nat q)) by lia. rewrite A. remember (Z.to_nat q) as i.
  do 64 (destruct i;[vm_compute;reflexivity|]);lia.
Qed.
Lemma selected st q : 0<=q<64 -> item st q = word st (key q) mod 2^32.
Proof.
  intro Q. destruct (leaf_bits st _ _ _ _ registers (field _ Q)) as [A [B R]]. rewrite total in B.
  unfold item. apply Z.bits_inj. intro j. destruct (Z_lt_ge_dec j 0).
  - now rewrite !Z.testbit_neg_r by lia.
  - destruct (Z_lt_ge_dec j 32).
    + rewrite !Z.mod_pow2_bits_low,Z.shiftr_spec,Z.mod_pow2_bits_low by lia. exact (R j ltac:(lia)).
    + now rewrite !Z.mod_pow2_bits_high by lia.
Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation E := (ev d st).
Lemma array_shift k q :
  0 <= q < 64 -> E (low k 6) = value 6 (63-q) ->
  E (RV.resize 32 (port k)) = value 32 (item st q).
Proof.
  intros Q L. pose proof (evaluate _ _ _ H registers) as A. rewrite total in A.
  unfold ev,RV.resize,RV.cast,port in *. cbn [evalExpr sfbits]. rewrite A,L.
  change (Sret (HMapBits (szBAnd
    (Build_SZ (Z.shiftr (pack st array mod 2^2048)
      ((((63-q) mod 2^6)*32) mod 2^32) mod 2^32) 32 false)
    (Build_SZ (2^32-1) 32 false))) = value 32 (item st q)).
  rewrite (Z.mod_small (63-q) (2^6) ltac:(lia)),(Z.mod_small ((63-q)*32) (2^32) ltac:(lia)).
  rewrite Pack.mask by (try lia;apply Z.mod_pos_bound;lia). reflexivity.
Qed.
End Run.
End NpcDeepJalTarget.
