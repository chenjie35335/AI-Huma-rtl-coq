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
From Huma Require Import HumaDutCsrNormalMisa HumaDutCsrNormalReadResult HumaDutCsrNormalData.
Module CsrNormalMisaValue.
Import CsrNormalMisa.
Definition stable (s:nat->IFF) k :=
  forall j, (j<k)%nat ->
  let old := fst (s j) in
  run old = true -> hit old = true -> word old 323818 = word old 235483.
Theorem fixed start env s k :
  DutTrace.legal start env s k -> stable s k -> k<>O ->
  word (fst (s k)) 235483 = reset_value.
Proof.
  induction k as [|j IH];[intros L Q N;contradiction|]. intros L Q _.
  destruct (edge _ _ _ _ L) as (_ & X & Y). rewrite X.
  destruct (run (fst (s j))) eqn:B;[|reflexivity].
  assert (N:j<>O) by (intro T;discriminate (Y T)).
  assert (R:stable s j) by (intros m J;apply Q;lia).
  specialize (IH (DutEdge.previous _ _ _ _ L) R N). unfold next.
  destruct (hit (fst (s j))) eqn:W;[rewrite (Q j ltac:(lia) B W)|];exact IH.
Qed.
Theorem reference_fixed start env s k :
  DutTrace.legal start env s (S k) -> PhysicalGuard.active (fst (s (S k))) ->
  stable s k -> word (fst (s (S k))) 232775 = reset_value.
Proof.
  intros L A Q. rewrite (proj1 (edge _ _ _ _ L)).
  apply (fixed _ _ _ _ (DutEdge.previous _ _ _ _ L) Q). intro T. subst k.
  pose proof (proj1 (proj2 (proj1 (EdgeRetire.active_iff _ _ _ _ L) A))) as R.
  destruct L as (m & ins & outs & rows & _ & _ & _ & _ & _ & Y & _).
  pose proof (Retire.unique _ _ _ _ _ R Y). discriminate.
Qed.
Definition latest (s:nat->IFF) k j :=
  (j<k)%nat /\ run (fst (s j)) = true /\ hit (fst (s j)) = true /\
  forall h, (j<h<k)%nat -> run (fst (s h)) = true /\ hit (fst (s h)) = false.
Lemma origin s k : value_at s k = reset_value \/
  exists j, latest s k j /\ value_at s k = word (fst (s j)) 323818.
Proof.
  induction k as [|j IH];[left;reflexivity|]. cbn [value_at].
  destruct (run (fst (s j))) eqn:R;[|left;reflexivity].
  destruct (hit (fst (s j))) eqn:W.
  - right. exists j. split;[|reflexivity]. unfold latest;repeat split;auto;try lia. all: intros;lia.
  - destruct IH as [X|(l & (T & U & B & Y) & X)];[left;exact X|].
    right. exists l. split;[|exact X]. unfold latest. split;[lia|]. refine (conj U (conj B _)).
    intros h P. destruct (Nat.eq_dec h j) as [->|N];[exact (conj R W)|apply Y;lia].
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma inactive : bitSlice (word st 232775) 30 32 = 2 -> CsrNormalData.prior st = 0.
Proof.
  intro M.
  assert (U:PhysicalGuard.read d st 66506 true).
  { apply (compute _ _ H 66506 1 11 60 (test (RV.lit 2 2)
     (tap_expr 2 (Tap 232775 32 (Some 30) 846 809))) 1 ltac:(vm_compute;reflexivity)).
    destruct (good_tap d st H 2 (Tap 232775 32 (Some 30) 846 809)
      ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as [B X].
    unfold ev,test,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st). rewrite X.
    change (pick st 2 (Tap 232775 32 (Some 30) 846 809)) with (bitSlice (word st 232775) 30 32).
    now rewrite M. }
  assert (A:good d st 8 (RV.lit 8 64) 64) by (split;[lia|reflexivity]).
  assert (B:good d st 8 (RV.lit 8 32) 32) by (split;[lia|reflexivity]).
  destruct (mux d st H 66511 42 268 8 66506 (RV.lit 8 64) (RV.lit 8 32) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) U A B) as [_ X].
  assert (F:PhysicalGuard.read d st 72559 false).
  { apply (compute _ _ H 72559 1 94 941 (test (RV.lit 8 32) (node 66511)) 0 ltac:(vm_compute;reflexivity)).
    unfold ev,test,RV.resize,RV.cast in *. cbn [evalExpr]. rewrite X. reflexivity. }
  assert (Z0:good d st 64 (RV.lit 64 0) 0) by (split;[lia|reflexivity]).
  destruct (mux d st H 72564 820 195 64 72559 (node 72546) (RV.lit 64 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) F
    (PhysicalPc.get _ _ H 72546 64 820 44 ltac:(vm_compute;auto)) Z0) as [_ Y].
  change (rd d st 72564 = value 64 0) in Y.
  rewrite (proj1 (typed _ _ H 820 195 72564 64 ltac:(vm_compute;auto))) in Y.
  unfold CsrNormalData.prior,word. rewrite Y. reflexivity.
Qed.
End Circuit.
End CsrNormalMisaValue.
