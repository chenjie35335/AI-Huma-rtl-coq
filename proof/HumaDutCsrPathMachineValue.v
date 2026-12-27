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
From Huma Require Import HumaDutCsrPathHeld HumaDutCsrPathReadPort HumaDutCsrNormalReadView
 HumaDutCsrReadonly HumaDutCsrNormalBuffer HumaDutCsrNormalPort HumaDutCsrNormalRequest
 HumaDutRdLookup HumaDutRdPlan HumaDutRdDecode HumaDutUpper HumaDutNoWrite HumaDutUValue
 HumaDutGprAddr HumaDutResult HumaDutResultPath HumaDutCsrPathRequest HumaDutCsrNormalImmediate.
From Huma Require Import HumaDutCsrPathLookup HumaDutCsrPathPermit.
From Huma Require Import HumaDutCsrPathTrapHeld HumaDutCsrNormalPins.
From Huma Require Import HumaDutCsrPathMachineTail HumaDutCsrPathMachineHeld HumaDutCsrPathView.
Module CsrPathMachineValue.
Import CsrNormalReadHead CsrNormalReadSelect CsrNormalReadResult CsrPathMachineHeld.
Lemma captured d old st f : observed d old -> DutEdge.updates d old st ->
 word st (CsrPathMachineTail.pin (address f))=word old (physical f).
Proof.
 intros H U. destruct f.
 - exact (CsrReadonly.sample d old H st 232780 32 235475 846 814 848 834 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)
    (PhysicalPc.get _ _ H 235475 32 848 834 ltac:(vm_compute;auto))).
 - exact (CsrReadonly.sample d old H st 232773 32 235486 846 807 848 845 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)
    (PhysicalPc.get _ _ H 235486 32 848 845 ltac:(vm_compute;auto))).
 - exact (CsrReadonly.sample d old H st 232775 32 235483 846 809 848 842 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)
    (PhysicalPc.get _ _ H 235483 32 848 842 ltac:(vm_compute;auto))).
 - exact (CsrReadonly.sample d old H st 232778 32 235490 846 812 848 849 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)
    (PhysicalPc.get _ _ H 235490 32 848 849 ltac:(vm_compute;auto))).
Qed.
Lemma physical_value d st f : observed d st -> word st 53425=address f ->
 word st 57202=word st (physical f).
Proof.
 intros H E. pose proof (CsrPathReadPort.bus _ _ H) as X. rewrite E in X.
 destruct f;cbn [physical address Z.eqb Pos.eqb] in X |- *;rewrite ?Z.lor_0_l,?Z.lor_0_r in X;exact X.
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma actual f : rv32 st -> flag st 223308=true -> word st 216475=address f ->
  CsrNormalData.prior st = Z.land (word st (CsrPathMachineTail.pin (address f))) (CsrPathMachineTail.bits (address f)).
Proof.
 intros M F X.
 assert (Q:CsrPathMachineTail.machine (word st 216475)).
 { rewrite X. destruct f;unfold CsrPathMachineTail.machine;cbn [In address];tauto. }
 destruct (CsrPathMachineTail.route _ _ H Q) as [A B]. rewrite X in A,B. clear Q.
 assert (R0:0<=CsrPathMachineTail.bits (address f)<2^32) by (destruct f;vm_compute;split;discriminate || reflexivity).
 assert (J0:epc (address f)=false) by (destruct f;reflexivity).
 set (q:=word st (CsrPathMachineTail.pin (address f))) in *.
 set (m:=CsrPathMachineTail.bits (address f)) in *.

 destruct (CsrNormalReadHead.head _ _ H) as [D N]. rewrite A in D. rewrite B in N.
 pose proof (CsrPathView.masked _ _ H _ _ R0 D N) as Z0.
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
  rewrite X in U. change (PhysicalGuard.read d st 72537 (epc (address f))) in U. rewrite J0 in U.
  pose proof (mux d st H 72546 820 44 64 72537 (node 72523) (node 72505) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) U Q K) as J.
  pose proof (tap_bit _ _ H 72559 94 941 ltac:(vm_compute;auto)) as R.
  rewrite (word_length _ _ H M) in R.
  destruct (mux d st H 72564 820 195 64 72559 (node 72546) (RV.lit 64 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) R J G) as [_ Y].

 change (rd d st 72564 = value 64 (Z.land q m)) in Y.
 rewrite (proj1 (typed _ _ H 820 195 72564 64 ltac:(vm_compute;auto))) in Y.
 unfold CsrNormalData.prior. unfold word at 1. rewrite Y.
 change (bitSlice (Z.land q m) 0 32=Z.land q m).
 rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.pow_0_r,Z.div_1_r. apply Z.mod_small.
 exact (HumaStoreChecker.bitwise_bounded Z.land andb q m 32 Z.land_spec eq_refl ltac:(lia) (proj1 D) R0).
Qed.

End Circuit.
Lemma common d st f : observed d st -> rv32 st -> word st 216475=address f ->
 bitSlice (word st 74574) 0 32=Z.land (word st (CsrPathMachineTail.pin (address f))) (CsrPathMachineTail.bits (address f)).
Proof.
 intros H M X. pose proof (proj1 (CsrPathPermit.gates d st H)) as Gate. rewrite X in Gate.
 assert (Y0:CsrPathLookup.supported (address f)=true) by (destruct f;vm_compute;reflexivity).
 pose proof (actual _ _ H f M (eq_trans Gate Y0) X) as V.
 assert (Y:PhysicalGuard.read d st 74569 false).
 { pose proof (gate_or d st H 74569 500 212 74555 74560 _ _ ltac:(vm_compute;reflexivity)
    (BankRef.choose _ _ H 74555 491 97 836 ltac:(vm_compute;reflexivity) ltac:(lia))
    (BankRef.choose _ _ H 74560 491 98 324 ltac:(vm_compute;reflexivity) ltac:(lia))) as U.
   rewrite X in U. destruct f;exact U. }
 pose proof (widen _ _ _ _ (CsrNormalData.source d st H)) as W.
 destruct (mux d st H 74574 820 348 64 74569 (node 74542) (wide CsrNormalData.src) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) Y
    (PhysicalPc.get _ _ H 74542 64 819 566 ltac:(vm_compute;auto)) W) as [_ S0].
 assert (Z:word st 74574=CsrNormalData.prior st).
 { change (rd d st 74574=value 64 (CsrNormalData.prior st)) in S0.
   rewrite (proj1 (typed _ _ H 820 348 74574 64 ltac:(vm_compute;auto))) in S0.
   unfold word. now rewrite S0. }
 rewrite Z. pose proof (proj1 (CsrNormalData.source d st H)) as B.
 rewrite bitSlice_alt by lia. unfold bitSlice'. replace (32-0) with 32 by lia. rewrite Z.pow_0_r,Z.div_1_r,(Z.mod_small _ _ B),V.

 reflexivity.
Qed.
End CsrPathMachineValue.
