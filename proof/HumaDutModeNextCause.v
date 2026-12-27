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
From Huma Require Import HumaDutPc HumaDutInput HumaDutSeqDecode.
From Huma Require Import HumaDutModeDut HumaDutModeTrace HumaDutModeRef HumaDutModeEvent
  HumaDutFetchLine HumaDutNpcFetch HumaDutPriority HumaDutLdStep.
Import ModeDut ModeEvent.
From Huma Require Import HumaDutModeStep.
From Huma Require Import HumaDutModeNextTrap HumaDutModeNextRef.
Module ModeNextCause.
(* The priority chain for synchronous exceptions in the generated reference.
   Interrupts use a separate selector. *)
Definition exception st :=
  if flag st 224209 then 3 else
  if flag st 224154 then 12 else
  if flag st 224101 then 1 else
  if flag st 224069 then 2 else
  if flag st 215646 then 0 else
  if flag st 214139 then 11 else
  if flag st 214080 then 9 else
  if flag st 214000 then 8 else
  if flag st 213889 then 6 else
  if flag st 213830 then 4 else
  if flag st 213766 then 15 else
  if flag st 213686 then 13 else
  0.
Lemma reference d st : observed d st -> ModeNextRef.cause st = exception st.
Proof.
  intro H. assert (X0 : good d st 5 (RV.lit 5 0) 0) by (split;[lia|reflexivity]).
  pose proof (LoadLogic.mux d st H 213701 830 869 5 213686 (RV.lit 5 13) (RV.lit 5 0) _ 13 _
    ltac:(vm_compute;reflexivity) ltac:(lia)
    (tap_bit _ _ H 213686 830 388 ltac:(vm_compute;auto))
    ltac:(split;[lia|reflexivity]) X0) as X213701.
  pose proof (LoadLogic.mux d st H 213781 831 150 5 213766 (RV.lit 5 15) (node 213701) _ 15 _
    ltac:(vm_compute;reflexivity) ltac:(lia)
    (tap_bit _ _ H 213766 830 389 ltac:(vm_compute;auto))
    ltac:(split;[lia|reflexivity]) X213701) as X213781.
  pose proof (LoadLogic.mux d st H 213841 831 426 5 213830 (RV.lit 5 4) (node 213781) _ 4 _
    ltac:(vm_compute;reflexivity) ltac:(lia)
    (tap_bit _ _ H 213830 828 787 ltac:(vm_compute;auto))
    ltac:(split;[lia|reflexivity]) X213781) as X213841.
  pose proof (LoadLogic.mux d st H 213904 832 206 5 213889 (RV.lit 5 6) (node 213841) _ 6 _
    ltac:(vm_compute;reflexivity) ltac:(lia)
    (tap_bit _ _ H 213889 828 788 ltac:(vm_compute;auto))
    ltac:(split;[lia|reflexivity]) X213841) as X213904.
  pose proof (LoadLogic.mux d st H 214008 832 342 5 214000 (RV.lit 5 8) (node 213904) _ 8 _
    ltac:(vm_compute;reflexivity) ltac:(lia)
    (tap_bit _ _ H 214000 247 367 ltac:(vm_compute;auto))
    ltac:(split;[lia|reflexivity]) X213904) as X214008.
  pose proof (LoadLogic.mux d st H 214088 832 474 5 214080 (RV.lit 5 9) (node 214008) _ 9 _
    ltac:(vm_compute;reflexivity) ltac:(lia)
    (tap_bit _ _ H 214080 247 368 ltac:(vm_compute;auto))
    ltac:(split;[lia|reflexivity]) X214008) as X214088.
  pose proof (LoadLogic.mux d st H 214149 833 88 5 214139 (RV.lit 5 11) (node 214088) _ 11 _
    ltac:(vm_compute;reflexivity) ltac:(lia)
    (tap_bit _ _ H 214139 247 369 ltac:(vm_compute;auto))
    ltac:(split;[lia|reflexivity]) X214088) as X214149.
  pose proof (LoadLogic.mux d st H 215654 833 198 5 215646 (RV.lit 5 0) (node 214149) _ 0 _
    ltac:(vm_compute;reflexivity) ltac:(lia)
    (tap_bit _ _ H 215646 831 154 ltac:(vm_compute;auto))
    ltac:(split;[lia|reflexivity]) X214149) as X215654.
  pose proof (LoadLogic.mux d st H 224085 833 305 5 224069 (RV.lit 5 2) (node 215654) _ 2 _
    ltac:(vm_compute;reflexivity) ltac:(lia)
    (tap_bit _ _ H 224069 824 595 ltac:(vm_compute;auto))
    ltac:(split;[lia|reflexivity]) X215654) as X224085.
  pose proof (LoadLogic.mux d st H 224112 833 411 5 224101 (RV.lit 5 1) (node 224085) _ 1 _
    ltac:(vm_compute;reflexivity) ltac:(lia)
    (tap_bit _ _ H 224101 193 304 ltac:(vm_compute;auto))
    ltac:(split;[lia|reflexivity]) X224085) as X224112.
  pose proof (LoadLogic.mux d st H 224170 834 73 5 224154 (RV.lit 5 12) (node 224112) _ 12 _
    ltac:(vm_compute;reflexivity) ltac:(lia)
    (tap_bit _ _ H 224154 190 106 ltac:(vm_compute;auto))
    ltac:(split;[lia|reflexivity]) X224112) as X224170.
  pose proof (LoadLogic.mux d st H 224223 834 178 5 224209 (RV.lit 5 3) (node 224170) _ 3 _
    ltac:(vm_compute;reflexivity) ltac:(lia)
    (tap_bit _ _ H 224209 246 101 ltac:(vm_compute;auto))
    ltac:(split;[lia|reflexivity]) X224170) as X224223.
  destruct X224223 as [_ Y]. change (rd d st 224223 = value 5 (exception st)) in Y.
  rewrite (proj2 (PhysicalPc.get _ _ H 224223 5 834 178 ltac:(vm_compute;auto))) in Y. now injection Y.
Qed.
Definition checks old st :=
  let m := TrapLogic.mode old in let mask := word old 235492 in
  let code := ModeNextTrap.cause old in
  if m <? 3 then
    code <> exception st -> TrapCases.fired mask code = TrapCases.fired mask (exception st)
  else ModeNextTrap.bypass (word old 89888) = true -> TrapCases.fired mask code = false.
Lemma exact d old st : observed d st -> (checks old st <-> ModeNextTrap.aligned old st).
Proof.
  intro H. unfold checks,ModeNextTrap.aligned. rewrite (reference d st H).
  destruct (TrapLogic.mode old <? 3); [|reflexivity].
  destruct (Z.eq_dec (ModeNextTrap.cause old) (exception st));intuition congruence.
Qed.
End ModeNextCause.
