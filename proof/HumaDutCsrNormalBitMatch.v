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
From Huma Require Import HumaDutBankStep HumaDutCsrRead HumaDutCsrPins HumaDutLoadHistory
  HumaDutLoadFetch HumaDutRobFlags HumaDutReadRoute.
From Huma Require HumaEmbed.
From Huma Require Import HumaDutBankRead HumaDutTrapLogic HumaDutTrapAgreement HumaDutTrapPriority
  HumaDutTrapCases HumaDutLdEnable HumaDutInterrupt HumaDutRetire.
From Huma Require Import HumaDutGrant HumaDutTransactions HumaDutPc HumaDutModeDut HumaDutCsrCause.
Import Transactions.
From Huma Require Import HumaDutCsrNormalStep HumaDutCsrNormalDut HumaDutCsrNormalAlias
  HumaDutCsrNormalInject HumaDutCsrNormalMasks HumaDutModeEvent HumaDutSeqDecode
  HumaDutStatusRef HumaDutStatusBits.
From Huma Require Import HumaDutCsrNormalData HumaDutCsrNormalEpc HumaDutCsrNormalRef
  HumaDutCsrNormalAligned HumaDutCsrNormalTrim HumaDutCsrNormalPort HumaDutCsrNormalWrite
  HumaStoreChecker HumaCsrChecker.
Import Bus.
Local Open Scope Z_scope.
Module CsrNormalBitMatch.
Import CsrNormalData CsrNormalPort CsrNormalAligned.
Definition drive m x q :=
  if m =? 2 then Z.lor x q else if m =? 3 then Z.land (inv32 x) q else x.
Lemma computed st : modify st = drive (mode st) (selected st) (prior st).
Proof.
  unfold mode,selected,modify,drive. destruct (clears_i st);[apply Z.land_comm|].
  destruct (modifies st 24691);[apply Z.lor_comm|].
  destruct (writes_i st);[reflexivity|].
  destruct (modifies st 12403);[apply Z.land_comm|].
  destruct (modifies st 8307);[apply Z.lor_comm|reflexivity].
Qed.
Definition low a := if a =? 0x341 then 2 else if a =? 0x141 then 1 else 0.
Definition preserved a q := if a =? 0x341 then q else 0.
Definition target a q x :=
  if a =? 0x341 then CsrNormalEpc.retain 2 q x
  else if a =? 0x141 then CsrNormalRef.trim true (CsrNormalEpc.retain 1 q x) else x.
Lemma layout a q x : 0<=x<2^32 ->
  target a q x = x / 2^(low a) * 2^(low a) + preserved a q mod 2^(low a).
Proof.
  intro X. unfold target,low,preserved. destruct (a =? 0x341);
    [exact (CsrNormalTrim.shape 2 q x ltac:(lia) X)|].
  destruct (a =? 0x141).
  - rewrite CsrNormalTrim.shape by lia.
    change ((x/2*2+q mod 2)/2*2 = x/2*2+0).
    rewrite Z.div_add_l,(Z.div_small (q mod 2) 2 (Z.mod_pos_bound q 2 ltac:(lia))) by lia. lia.
  - rewrite Z.pow_0_r,Z.div_1_r,Z.mod_1_r. lia.
Qed.
Lemma compare a q x y : 0<=x<2^32 ->
  (y = target a q x <-> y mod 2^(low a) = preserved a q mod 2^(low a) /\
    y / 2^(low a) = x / 2^(low a)).
Proof.
  intro X. rewrite layout by exact X.
  set (n:=2^low a). assert (P:0<n).
  { unfold n,low. destruct (a =? 0x341),(a =? 0x141);cbv;reflexivity. }
  split.
  - intro Y. rewrite Y. split.
    + rewrite Z.add_comm,Z.mod_add,Z.mod_mod by lia. reflexivity.
    + rewrite Z.div_add_l,(Z.div_small _ _ (Z.mod_pos_bound _ _ P)) by lia. lia.
  - intros [U V]. rewrite <- U,<- V. pose proof (Z.div_mod y n ltac:(lia)). nia.
Qed.
Definition reads m i x :=
  ((m =? 2) || (m =? 3)) && negb (Z.testbit x i).
Lemma visible m i x u v : 0<=i<32 ->
  (Z.testbit (drive m x u) i = Z.testbit (drive m x v) i <->
   (reads m i x = true -> Z.testbit u i = Z.testbit v i)).
Proof.
  intro I. unfold drive,reads.
  destruct (m =? 2),(m =? 3);rewrite ?Z.lor_spec,?Z.land_spec,?inv_bit by lia;
    destruct (Z.testbit x i),(Z.testbit u i),(Z.testbit v i);cbn;intuition discriminate.
Qed.
Lemma high a m x u v :
  0<=drive m x u<2^32 -> 0<=drive m x v<2^32 ->
  (drive m x u / 2^(low a) = drive m x v / 2^(low a) <->
   forall i, low a<=i<32 -> reads m i x = true -> Z.testbit u i = Z.testbit v i).
Proof.
  intros U V. assert (L:0<=low a) by (unfold low;destruct (a =? 0x341),(a =? 0x141);lia).
  rewrite <- !Z.shiftr_div_pow2 by lia. split.
  - intros X i I. apply (proj1 (visible m i x u v ltac:(exact (conj (Z.le_trans _ _ _ L (proj1 I)) (proj2 I))))).
    pose proof (f_equal (fun y=>Z.testbit y (i-low a)) X) as W. cbn beta in W.
    rewrite !Z.shiftr_spec in W by lia. now replace (i-low a+low a) with i in W by lia.
  - intro X. apply Z.bits_inj'. intros i I. rewrite !Z.shiftr_spec by lia.
    destruct (Z.lt_ge_cases (i+low a) 32) as [B|B].
    + apply (proj2 (visible m (i+low a) x u v ltac:(lia))). apply X;lia.
    + rewrite <- (Z.mod_small _ _ U),<- (Z.mod_small _ _ V),!Z.mod_pow2_bits_high by lia. reflexivity.
Qed.
Definition low_bits old st c :=
  let m := mode st in let x := selected st in let q := read_csr old in
  let y := drive m x q in
  (addr c = 0x341 -> y mod 4 = word st (pre (cs c)) mod 4) /\
  (addr c = 0x141 -> y mod 2 = 0).
Definition read_bits old st c :=
  forall i, low (addr c) <= i < 32 ->
    reads (mode st) i (selected st) = true ->
    Z.testbit (read_csr old) i = Z.testbit (prior st) i.
Definition consistent old st c := low_bits old st c /\ read_bits old st c.
Lemma low_exact old st c :
  let a := addr c in let q := word st (pre (cs c)) in
  low_bits old st c <->
   drive (mode st) (selected st) (read_csr old) mod 2^low a =
   preserved a q mod 2^low a.
Proof.
  unfold low_bits,low,preserved. cbv zeta.
  destruct (Z.eqb_spec (addr c) 0x341) as [M|M].
  - split;[intros [A _];exact (A M)|]. intro A;split;[exact (fun _=>A)|intros T;lia].
  - destruct (Z.eqb_spec (addr c) 0x141) as [S|S].
    + split;[intros [_ A];exact (A S)|]. intro A;split;[intros T;lia|exact (fun _=>A)].
    + rewrite Z.pow_0_r,!Z.mod_1_r. tauto.
Qed.
Lemma exact_write old st c d :
  observed d st -> 0<=CsrNormalPort.result old<2^32 ->
  ctrl old = mode st -> operand old = selected st ->
  (CsrNormalPort.result old =
    CsrNormalRef.trim (addr c =? 0x141) (CsrNormalWrite.computed st c)
   <-> consistent old st c).
Proof.
  intros H B M X.
  assert (R:CsrNormalPort.result old = drive (mode st) (selected st) (read_csr old)).
  { unfold CsrNormalPort.result. rewrite M,X. reflexivity. }
  assert (Y:CsrNormalRef.trim (addr c =? 0x141) (CsrNormalWrite.computed st c)
    = target (addr c) (word st (pre (cs c))) (modify st)).
  { unfold CsrNormalWrite.computed,target. destruct (Z.eqb_spec (addr c) 0x341) as [T|T];
      [rewrite T;reflexivity|]. destruct (addr c =? 0x141);reflexivity. }
  pose proof (CsrNormalTrim.bounded d st H) as Q. rewrite R in B.
  unfold consistent,read_bits. rewrite Y,R,compare by exact Q. rewrite low_exact.
  rewrite computed in Q |- *. rewrite (high _ _ _ _ _ B Q). tauto.
Qed.
End CsrNormalBitMatch.
