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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqPack.
Import Stq StqPack.
Module StqArray.
(* Recover the shape once. The checks below require every leaf to be a
   real FF and every read port to use exactly the recovered expression. *)
Fixpoint reify (a b:list RV.equation) (e:RV.expr) : tree :=
  match e with
  | VExprId k =>
    let hit := if k <? 248067 then nth_error a (Z.to_nat (k-246510))
               else nth_error b (Z.to_nat (k-248067)) in
    Leaf k (match hit with Some r => RV.width r | None => 0 end)
  | VExprBinOp VBinBOr (VExprBinOp VBinShl (VExprCast _ l) _) r =>
    Cat (reify a b l) (reify a b r)
  | _ => Leaf 0 0 end.
Definition array := Eval vm_compute in
  match row_at cells 224 8 with
  | Some (RV.Eqn _ _ _ _ (VExprBinOp VBinBAnd (VExprCast _ (VExprBinOp VBinShr e _)) _)) =>
    reify (bank 856) (bank 857) e
  | _ => Leaf 0 0 end.
Lemma registers : ok array.
Proof. vm_compute. reflexivity. Qed.
Lemma total : size array = 10624.
Proof. vm_compute. reflexivity. Qed.
Definition port k := VExprBinOp VBinShr (expr array) (VExprBinOp VBinMul (low k 6) (RV.num 166)).
Definition start q := (63-q)*166.
Definition item st q := Z.shiftr (pack st array mod 2^10624) (start q) mod 2^166.
Definition base q :=
  nth (Z.to_nat q)
    [247239;247547;247855;248163;248471;248779;248919;248947;
     248975;249003;247267;247295;247323;247351;247379;247407;
     247435;247463;247491;247519;247575;247603;247631;247659;
     247687;247715;247743;247771;247799;247827;247883;247911;
     247939;247967;247995;248023;248051;248079;248107;248135;
     248191;248219;248247;248275;248303;248331;248359;248387;
     248415;248443;248499;248527;248555;248583;248611;248639;
     248667;248695;248723;248751;248807;248835;248863;248891] 0.
Definition field_at q o delta w :=
  match at_offset array (o + start q) with
  | Some (k,n) => (k =? base q + delta) && (n =? w)
  | None => false end.
Definition layout q :=
  field_at q 160 8 1 && field_at q 159 18 1 && field_at q 158 19 1 &&
  field_at q 87 12 32 && field_at q 55 2 32 && field_at q 52 6 3.
Lemma all_fields : forallb (fun n => layout (Z.of_nat n)) (seq 0 64) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fields q : 0 <= q < 64 -> layout q = true.
Proof.
  intro B. pose proof (proj1 (forallb_forall _ _) all_fields (Z.to_nat q)
    (proj2 (in_seq 64 0 (Z.to_nat q)) ltac:(lia))) as X.
  cbv beta in X. now rewrite Z2Nat.id in X by lia.
Qed.
Lemma field_value st q o delta w n :
  0 <= q < 64 -> field_at q o delta w = true -> 0 < n <= w -> 0 <= o /\ o+n <= 166 ->
  bitSlice (item st q) o (o+n) = word st (base q + delta) mod 2^n.
Proof.
  intros Q F N O. unfold field_at in F.
  destruct (at_offset array (o + start q)) as [[k u]|] eqn:E;[|discriminate].
  rewrite andb_true_iff,!Z.eqb_eq in F. destruct F as [-> ->].
  destruct (leaf_bits st _ _ _ _ registers E) as [A [B R]]. rewrite total in B.
  rewrite bitSlice_alt by lia. unfold bitSlice', item.
  replace (o+n-o) with n by lia. rewrite <- Z.shiftr_div_pow2 by lia.
  apply Z.bits_inj. intro j. destruct (Z_lt_ge_dec j 0).
  - now rewrite !Z.testbit_neg_r by lia.
  - destruct (Z_lt_ge_dec j n).
    + rewrite !Z.mod_pow2_bits_low by lia. rewrite Z.shiftr_spec by lia.
      rewrite Z.mod_pow2_bits_low,Z.shiftr_spec,Z.mod_pow2_bits_low by lia.
      rewrite <- (R j ltac:(lia)). f_equal. lia.
    + now rewrite !Z.mod_pow2_bits_high by lia.
Qed.
End StqArray.
