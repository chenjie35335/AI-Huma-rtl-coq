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
From Huma Require Import HumaDutBankDut HumaDutCsrPrecise HumaCsrBank HumaCsr.
Import PhysicalCsr.
Local Open Scope Z_scope.
From Huma Require HumaEmbed.
Module StatusBits.
Definition field x i w := bitSlice x i (i+w).
Definition machine x m pie ie :=
  parts (parts (field x 13 19) (parts m (field x 8 3) 2 3) 19 5)
    (parts (parts pie (field x 4 3) 1 3) (parts ie (field x 0 3) 1 3) 4 4) 24 8.
Definition supervisor x s pie ie :=
  parts (parts (field x 9 23) (parts s (field x 6 2) 1 2) 23 3)
    (parts (parts pie (field x 2 3) 1 3) (parts ie (field x 0 1) 1 1) 4 2) 26 6.
Definition dut (toS:bool) x m :=
  if toS then supervisor x (Z.b2z (m =? 1)) (field x 1 1) 0
  else machine x m (field x 3 1) 0.
Definition layout x pp sp mpie spie mie sie :=
  parts (parts (parts (field x 13 19) pp 19 2) (parts (field x 9 2) sp 2 1) 21 3)
    (parts (parts (parts mpie (field x 6 1) 1 1) (parts spie (field x 4 1) 1 1) 2 2)
           (parts (parts mie (field x 2 1) 1 1) (parts sie (field x 0 1) 1 1) 2 2) 4 4) 24 8.
Definition reference (toS:bool) x m :=
  layout x (if toS then field x 11 2 else m) (if toS then field m 0 1 else field x 8 1)
    (if toS then field x 7 1 else field x 3 1) (if toS then field x 1 1 else field x 5 1)
    (if toS then field x 3 1 else 0) (if toS then 0 else field x 1 1).
Lemma part_bit a b w n i : 0<=i<w+n -> 0<=n ->
  Z.testbit (parts a b w n) i =
   (if i <? n then Z.testbit b i else Z.testbit a (i-n)).
Proof.
  intros I N. unfold parts. rewrite Z.lor_spec.
  destruct (i <? n) eqn:D.
  - apply Z.ltb_lt in D. rewrite Z.shiftl_spec_low,Z.mod_pow2_bits_low by lia. reflexivity.
  - apply Z.ltb_ge in D. rewrite Z.shiftl_spec,(Z.mod_pow2_bits_high b),Z.mod_pow2_bits_low by lia.
    apply orb_false_r.
Qed.
Lemma field_bit x o n i : 0<=o -> 0<=i<n ->
  Z.testbit (field x o n) i = Z.testbit x (i+o).
Proof.
  intros O I. unfold field. rewrite bitSlice_alt by lia. unfold bitSlice'.
  rewrite Z.mod_pow2_bits_low, <- Z.shiftr_div_pow2,Z.shiftr_spec by lia. reflexivity.
Qed.
Lemma bound a b w n : 0<=w -> 0<=n -> 0<=parts a b w n<2^(w+n).
Proof.
  intros W N. unfold parts.
  assert (A:0<=a mod 2^w<2^w) by (apply Z.mod_pos_bound;apply Z.pow_pos_nonneg;lia).
  assert (B:0<=b mod 2^n<2^n) by (apply Z.mod_pos_bound;apply Z.pow_pos_nonneg;lia).
  assert (D:Z.land (Z.shiftl (a mod 2^w) n) (b mod 2^n) = 0).
  { apply Z.bits_inj'. intros i I. rewrite Z.land_spec,Z.bits_0.
    destruct (Z.lt_ge_cases i n).
    - rewrite Z.shiftl_spec_low by lia. reflexivity.
    - rewrite Z.mod_pow2_bits_high by lia. apply andb_false_r. }
  rewrite <- Z.lxor_lor, <- Z.add_nocarry_lxor by exact D.
  rewrite Z.shiftl_mul_pow2,Z.pow_add_r by lia. nia.
Qed.
Lemma bounded a b : 0<=a<2^32 -> 0<=b<2^32 ->
  (forall i:nat, (i<32)%nat -> Z.testbit a (Z.of_nat i) = Z.testbit b (Z.of_nat i)) -> a=b.
Proof.
  intros A B Q. apply Z.bits_inj'. intros i I. destruct (Z.lt_ge_cases i 32).
  - rewrite <- (Z2Nat.id i I). apply Q;lia.
  - rewrite <- (Z.mod_small _ _ A), <- (Z.mod_small _ _ B).
    rewrite !Z.mod_pow2_bits_high by lia;reflexivity.
Qed.
Ltac status_bit :=
  repeat match goal with
  | |- context [Z.testbit (parts ?a ?b ?w ?n) ?i] =>
    rewrite (part_bit a b w n i ltac:(vm_compute;split;discriminate || reflexivity) ltac:(vm_compute;discriminate));
    let z := eval vm_compute in (i <? n) in change (i <? n) with z;
    cbn beta iota
  | |- context [Z.testbit (field ?x ?o ?n) ?i] =>
    rewrite (field_bit x o n i ltac:(vm_compute;discriminate) ltac:(vm_compute;split;discriminate || reflexivity))
  end; reflexivity.
Lemma machine_match x m : dut false x m = reference false x m.
Proof.
  unfold dut,reference,machine,layout. cbn beta iota.
  apply bounded;[apply (bound _ _ 24 8);lia|apply (bound _ _ 24 8);lia|].
  intro i. do 32 (destruct i;[intro;status_bit|]). lia.
Qed.
Lemma supervisor_match x m : m=0 \/ m=1 -> dut true x m = reference true x m.
Proof.
  intro M. unfold dut,reference,supervisor,layout. cbn beta iota.
  assert (K: Z.b2z (m =? 1) = field m 0 1) by (destruct M as [->| ->];reflexivity).
  rewrite K. apply bounded;[apply (bound _ _ 26 6);lia|apply (bound _ _ 24 8);lia|].
  intro i. do 32 (destruct i;[intro;status_bit|]). lia.
Qed.
Definition slice k i n := tap_expr n (Tap k 32 (Some i) 0 0).
Lemma slice_good d st (H:observed d st) k i n p r :
  located p r k 32 -> 0<=i -> 0<n -> i+n<=32 ->
  good d st n (slice k i n) (field (word st k) i n).
Proof.
  intros L I N B. exact (good_tap d st H n (Tap k 32 (Some i) p r) N
    ltac:(split;[exact L|cbn [offset size];lia])).
Qed.
End StatusBits.
