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
From Huma Require Import HumaDutCsrNormalReadHead HumaDutCsrNormalReadSelect
  HumaDutCsrNormalRead HumaDutCsrNormalSkip HumaDutCsrNormalData HumaStoreChecker
  HumaDutCsrNormalReadResult.
Import Bus.
Local Open Scope Z_scope.
Module CsrNormalReadView.
Import CsrNormalReadHead CsrNormalReadSelect CsrNormalReadResult.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma actual c : CsrNormalRead.shared c -> rv32 st -> enabled st (addr c) = true ->
  CsrNormalData.prior st = view st (addr c) (word st (pre (cs c))).
Proof.
  intros S M E. destruct (allowed _ _ E) as [F X].
  destruct (CsrNormalReadSelect.decode _ _ H c S X) as [A B].
  destruct (head _ _ H) as [D N]. rewrite A in D. rewrite B in N.
  pose proof (masked d st H _ _ D N) as Z0.
  pose proof (tap_bit _ _ H 223308 819 265 ltac:(vm_compute;auto)) as T. rewrite F in T.
  assert (G:good d st 64 (RV.lit 64 0) 0) by (split;[lia|reflexivity]).
  pose proof (mux d st H 72505 819 717 64 223308 (node 72492) (RV.lit 64 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) T Z0 G) as K.
  pose proof (tap_bit _ _ H 72518 42 269 ltac:(vm_compute;auto)) as P.
  pose proof (widen _ _ _ _ (crop _ _ H)) as W. rewrite (CsrWrite.same _ _ _ _ D) in W.
  pose proof (mux d st H 72523 819 868 64 72518 (wide cropped) (node 72505) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) P W K) as Q.
  pose proof (gate_or d st H 72537 500 219 219175 223203 _ _ ltac:(vm_compute;reflexivity)
    (CsrNormalSkip.select _ _ 219175 491 131 833 H ltac:(vm_compute;reflexivity) ltac:(lia))
    (CsrNormalSkip.select _ _ 223203 491 359 321 H ltac:(vm_compute;reflexivity) ltac:(lia))) as U.
  rewrite X in U. change (PhysicalGuard.read d st 72537 (epc (addr c))) in U.
  pose proof (mux d st H 72546 820 44 64 72537 (node 72523) (node 72505) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) U Q K) as J.
  pose proof (tap_bit _ _ H 72559 94 941 ltac:(vm_compute;auto)) as R.
  rewrite (word_length _ _ H M) in R.
  destruct (mux d st H 72564 820 195 64 72559 (node 72546) (RV.lit 64 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) R J G) as [_ Y].
  assert (V:rd d st 72564 = value 64 (view st (addr c) (word st (pre (cs c))))).
  { unfold view. destruct (epc (addr c)),(flag st 72518);exact Y. }
  rewrite (proj1 (typed _ _ H 820 195 72564 64 ltac:(vm_compute;auto))) in V.
  unfold CsrNormalData.prior. unfold word at 1. rewrite V.
  change (bitSlice (view st (addr c) (word st (pre (cs c)))) 0 32 = view st (addr c) (word st (pre (cs c)))).
  rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.pow_0_r,Z.div_1_r. apply Z.mod_small.
  pose proof (proj1 D) as L. unfold view. destruct (epc (addr c) && flag st 72518).
  - unfold clear. pose proof (Z.div_mod (word st (pre (cs c))) 4 ltac:(lia)).
    pose proof (Z.mod_pos_bound (word st (pre (cs c))) 4 ltac:(lia)).
    change (0<=word st (pre (cs c))/4*4<4294967296). lia.
  - apply (HumaStoreChecker.bitwise_bounded Z.land andb _ _ _ Z.land_spec eq_refl);try lia.
    unfold bits. destruct (addr c =? 833),(addr c =? 321);lia.
Qed.
End Circuit.
End CsrNormalReadView.
