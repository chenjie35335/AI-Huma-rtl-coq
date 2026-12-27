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
From Huma Require Import HumaDutCsrNormalReadHead HumaDutCsrNormalReadTail HumaDutCsrNormalRead
  HumaDutCsrNormalData HumaDutCsrNormalSkip HumaDutCsrNormalPins HumaStoreChecker.
Import Bus.
Local Open Scope Z_scope.
Module CsrNormalReadSelect.
Import CsrNormalReadHead.
Definition bits a := if a =? 833 then 4294967292 else if a =? 321 then 4294967294 else 4294967295.
Definition epc a := (833 =? a) || (321 =? a).
Definition clear q := q / 4 * 4.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma from_machine : 832<=word st 216475<=835 ->
  word st 69289 = CsrNormalReadTail.machine st /\ word st 72277 = CsrNormalReadTail.mask st.
Proof.
  intro T. destruct (CsrNormalReadTail.tail d st H T) as [D M].
  exact (conj (CsrWrite.same _ _ _ _ D) (CsrWrite.same _ _ _ _ M)).
Qed.
Lemma decode c : CsrNormalRead.shared c -> word st 216475 = addr c ->
  raw st = word st (pre (cs c)) /\ mask st = bits (addr c).
Proof.
  intros V E. unfold raw,mask. rewrite E.
  destruct V as [->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]];try (split;reflexivity).
  all: destruct (from_machine ltac:(rewrite E;cbv [addr BankPins.csr34
    CsrNormalPins.csr39 CsrNormalPins.csr40 CsrNormalPins.csr41];lia)) as [Y N].
  all: unfold CsrNormalReadTail.machine,CsrNormalReadTail.mask in Y,N;rewrite E in Y,N;rewrite Y,N;split;reflexivity.
Qed.
Lemma masked q a : good d st 32 (node 69498) q ->
  good d st 64 (node 72475) (bits a) ->
  good d st 64 (node 72492) (Z.land q (bits a)).
Proof.
  intros X Y.
  assert (R:0<=bits a<2^32) by (unfold bits;destruct (a=?833),(a=?321);lia).
  pose proof (HumaStoreChecker.bitwise_bounded Z.land andb q (bits a) 32 Z.land_spec eq_refl
    ltac:(change (0<=32);lia) (proj1 X) R) as B.
  split;[lia|]. apply (compute _ _ H 72492 64 819 565
    (VExprBinOp VBinBAnd (wide (node 69498)) (node 72475)) _ ltac:(vm_compute;reflexivity)).
  apply resize_same;[lia|lia|]. destruct (widen d st _ _ X) as [Q Z0]. destruct Y as [M N].
  unfold ev in *. cbn [evalExpr]. rewrite Z0,N.
  change (value 64 (Z.land ((q mod 2^64) mod 2^64) ((bits a mod 2^64) mod 2^64)) =
    value 64 (Z.land q (bits a))).
  rewrite !Z.mod_mod,(Z.mod_small _ _ Q),(Z.mod_small _ _ M) by lia. reflexivity.
Qed.
Definition cropped := join 32 2 (tap_expr 30 (Tap 69498 32 (Some 2) 819 414)) (RV.lit 2 0).
Lemma crop : good d st 32 cropped (clear (word st 69498)).
Proof.
  pose proof (proj1 (PhysicalPc.get _ _ H 69498 32 819 414 ltac:(vm_compute;auto))) as X.
  destruct (good_tap _ _ H 30 (Tap 69498 32 (Some 2) 819 414) ltac:(lia)
    ltac:(vm_compute;repeat constructor;discriminate)) as [B R].
  pose proof (join_value d st 30 2 _ (RV.lit 2 0) _ 0 ltac:(lia) ltac:(lia) R eq_refl) as J.
  unfold parts in J. rewrite (Z.mod_small _ _ B),Z.shiftl_mul_pow2,Z.lor_0_r in J by lia.
  cbn [pick offset key] in J. rewrite bitSlice_alt in J by lia. unfold bitSlice' in J.
  change (ev d st cropped = value 32 ((word st 69498/4 mod 2^30)*4)) in J.
  pose proof (Z.div_mod (word st 69498) 4 ltac:(lia)). pose proof (Z.mod_pos_bound (word st 69498) 4 ltac:(lia)).
  assert (D:0<=word st 69498/4<2^30) by lia.
  rewrite (Z.mod_small _ _ D) in J. split;[unfold clear;lia|exact J].
Qed.
End Circuit.
End CsrNormalReadSelect.
