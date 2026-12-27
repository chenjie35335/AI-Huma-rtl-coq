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
  HumaDutCsrNormalRead HumaDutCsrNormalSkip HumaDutCsrNormalData HumaStoreChecker.
Import Bus.
Local Open Scope Z_scope.
Module CsrNormalReadResult.
Import CsrNormalReadHead CsrNormalReadSelect.
Definition rv32 st := bitSlice (word st 232775) 30 32 <> 2.
Definition aligned st := bitSlice (word st 232775) 2 3 = 0.
Definition view st a q := if epc a && flag st 72518 then clear q else Z.land q (bits a).
Lemma allowed st a : enabled st a = true ->
  flag st 223308 = true /\ word st 216475 = a.
Proof.
  unfold enabled. rewrite !andb_true_iff,Z.eqb_eq. intros [[_ X] Y]. split;[|exact X].
  destruct (flag st 223308) eqn:F;[reflexivity|].
  destruct (CsrCommands.denied _ F) as (A & B & C & D & E & G).
  unfold BankRef.asserted in Y. rewrite A,B,C,D,E,G in Y. discriminate.
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma word_length : rv32 st -> flag st 72559 = true.
Proof.
  intro M. unfold rv32 in M.
  assert (U:PhysicalGuard.read d st 66506 false).
  { apply (compute _ _ H 66506 1 11 60 (test (RV.lit 2 2)
     (tap_expr 2 (Tap 232775 32 (Some 30) 846 809))) 0 ltac:(vm_compute;reflexivity)).
    destruct (good_tap d st H 2 (Tap 232775 32 (Some 30) 846 809)
      ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as [B X].
    unfold ev,test,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st). rewrite X.
    change (pick st 2 (Tap 232775 32 (Some 30) 846 809)) with (bitSlice (word st 232775) 30 32) in B |- *.
    assert (bitSlice (word st 232775) 30 32=0 \/ bitSlice (word st 232775) 30 32=1 \/
      bitSlice (word st 232775) 30 32=3) as [->|[->| ->]] by lia;reflexivity. }
  assert (A:good d st 8 (RV.lit 8 64) 64) by (split;[lia|reflexivity]).
  assert (B:good d st 8 (RV.lit 8 32) 32) by (split;[lia|reflexivity]).
  destruct (mux d st H 66511 42 268 8 66506 (RV.lit 8 64) (RV.lit 8 32) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) U A B) as [_ X].
  apply (ReadRoute.bit_value d st). apply (compute _ _ H 72559 1 94 941
    (test (RV.lit 8 32) (node 66511)) 1 ltac:(vm_compute;reflexivity)).
  unfold ev,test,RV.resize,RV.cast in *. cbn [evalExpr]. rewrite X. reflexivity.
Qed.
Lemma compressed : aligned st -> flag st 72518 = true.
Proof.
  intro A. unfold aligned in A.
  pose proof (proj2 (good_tap _ _ H 1 (Tap 232775 32 (Some 2) 846 809) ltac:(lia)
    ltac:(vm_compute;repeat constructor;discriminate))) as X.
  change (pick st 1 (Tap 232775 32 (Some 2) 846 809)) with (bitSlice (word st 232775) 2 3) in X.
  rewrite A in X.
  assert (Y:rd d st 66524 = value 8 32).
  { apply (compute _ _ H 66524 8 11 61 (VExprCond (tap_expr 1 (Tap 232775 32 (Some 2) 846 809))
      (RV.lit 8 16) (RV.lit 8 32)) 32 ltac:(vm_compute;reflexivity)).
    unfold ev,RV.resize,RV.cast in *. cbn [evalExpr]. rewrite X. reflexivity. }
  apply (ReadRoute.bit_value d st). apply (compute _ _ H 72518 1 42 269
    (test (node 66524) (RV.lit 8 32)) 1 ltac:(vm_compute;reflexivity)).
  unfold ev,test,RV.resize,RV.cast,node. cbn [evalExpr]. unfold rd in Y. now rewrite Y.
Qed.
End Circuit.
End CsrNormalReadResult.
