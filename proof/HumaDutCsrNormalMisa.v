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
From Huma Require Import HumaDutCsrNormalReadResult HumaDutInput.
Module CsrNormalMisa.
Definition reset_value := 1075056899.
Definition run st := flag st PhysicalGuard.running.
Definition hit st := CsrReadonly.write st 0x301.
Definition next st := if hit st then word st 323818 else word st 235483.
Section Circuit.
Variables d old:State.
Hypothesis H:observed d old.
Lemma data : good d old 32 (node 323408) (next old).
Proof.
  pose proof (CsrReadonly.select _ _ H 57301 952 769 ltac:(vm_compute;reflexivity) ltac:(lia)) as A.
  pose proof (tap_bit _ _ H 57254 302 524 ltac:(vm_compute;auto)) as E.
  pose proof (gate_and _ _ H 57302 306 249 57254 57301 _ _ ltac:(vm_compute;reflexivity) E A) as W.
  change (PhysicalGuard.read d old 57302 (hit old)) in W.
  assert (Q:good d old 32 (node 235483) (word old 235483)) by
    exact (PhysicalPc.get _ _ H 235483 32 848 842 ltac:(vm_compute;auto)).
  pose proof (CsrReadonly.passthrough d old H 323413 934 235483 _ ltac:(vm_compute;reflexivity) Q) as N.
  pose proof (mux d old H 323412 325 174 32 57302 (node 57455) (node 323413) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) W
    (PhysicalPc.get _ _ H 57455 32 322 724 ltac:(vm_compute;auto)) N) as Y.
  assert (G:PhysicalGuard.read d old 57456 (hit old)).
  { apply (compute _ _ H 57456 1 309 61 (VExprBinOp VBinBOr (RV.lit 1 0) (node 57302)) _
      ltac:(vm_compute;reflexivity)).
    unfold ev,RV.resize,RV.cast,node. cbn [evalExpr]. unfold PhysicalGuard.read in W.
    rewrite W. destruct (hit old);reflexivity. }
  pose proof (mux d old H 323408 329 457 32 57456 (node 323412) (node 235483) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) G Y Q) as T.
  unfold next. destruct (hit old) eqn:F;[rewrite <- (CsrWrite.misa _ _ H F)|];exact T.
Qed.
Lemma reset b x : PhysicalGuard.read d old 2 b -> good d old 32 (node 379531) x ->
  word old 323410 = if b then next old else reset_value.
Proof.
  intros R X.
  pose proof (mux d old H 323409 334 19 32 2 (node 323408) (node 379531) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) R data X) as T.
  assert (Z0:good d old 32 (RV.lit 32 reset_value) reset_value) by
    (split;[unfold reset_value;lia|reflexivity]).
  pose proof (mux d old H 323410 339 177 32 2 (node 323409) (RV.lit 32 reset_value) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) R T Z0) as M.
  rewrite (CsrWrite.same _ _ _ _ M). destruct b;reflexivity.
Qed.
End Circuit.
Lemma edge start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  word st 232775 = word old 235483 /\
  word st 235483 = (if run old then next old else reset_value) /\
  (j=O -> run old=false).
Proof.
  intros L old st. destruct (DutEdge.at_edge _ _ _ _ L) as [p [P U]].
  split;[exact (proj1 (CsrReadonly.bank p old P st U))|].
  pose proof (EdgeRetire.capture _ _ _ 235483 32 323410 848 842 339 177 P U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)) as C.
  fold old st in C. assert (W : word st 235483 = word old 323410) by (unfold word;rewrite C;reflexivity).
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [I D]]].
  assert (T : row_at inputs 7 1185 = Some (RV.Eqn 379531 32 false None (RV.resize 32 (RV.lit 1 0))))
    by (vm_compute;reflexivity).
  destruct (D _ _ _ T) as [v [Y V]].
  assert (X : good d old 32 (node 379531) v) by exact (conj Y (eq_trans (I _ _ _ T) V)).
  destruct (D _ _ _ Retire.reset_row) as [z [B Z0]].
  change (0<=z<2) in B. change (sfind 2 (env j) = value 1 z) in Z0.
  assert (R : rd d old 2 = value 1 z) by exact (eq_trans (I _ _ _ Retire.reset_row) Z0).
  assert (exists b,z=Z.b2z b) as [b ->] by
    (assert (z=0 \/ z=1) as [->| ->] by lia;[exists false|exists true];reflexivity).
  pose proof (proj2 (Retire.reset_path d old b H R)) as A.
  assert (N:run old=b) by (unfold run,flag,word;rewrite A;destruct b;reflexivity).
  rewrite N,W,(reset d old H b _ R X). split;[reflexivity|].
  intro J. subst j. destruct L as (m & ins & outs & rows & _ & _ & _ & _ & _ & [_ E] & _).
  change (sfind 2 (env O) = value 1 0) in E. rewrite E in Z0. destruct b;[discriminate|reflexivity].
Qed.
Fixpoint value_at (s:nat->IFF) (k:nat) : Z :=
  match k with
  | O => reset_value
  | S j => let old := fst (s j) in
      if run old then if hit old then word old 323818 else value_at s j
      else reset_value
  end.
Theorem replay start env s k :
  DutTrace.legal start env s k -> k<>O ->
  word (fst (s k)) 235483 = value_at s k.
Proof.
  induction k as [|j IH];[intros L X;contradiction|]. intros L _.
  destruct (edge _ _ _ _ L) as (_ & W & R). rewrite W. cbn [value_at].
  unfold next. destruct (run (fst (s j)));[|reflexivity].
  destruct (hit (fst (s j)));[reflexivity|]. apply IH;[exact (DutEdge.previous _ _ _ _ L)|].
  intro T. discriminate (R T).
Qed.
Theorem reference start env s k :
  DutTrace.legal start env s (S k) -> PhysicalGuard.active (fst (s (S k))) ->
  word (fst (s (S k))) 232775 = value_at s k.
Proof.
  intros L A. rewrite (proj1 (edge _ _ _ _ L)).
  apply (replay _ _ _ _ (DutEdge.previous _ _ _ _ L)). intro T. subst k.
  pose proof (proj1 (proj2 (proj1 (EdgeRetire.active_iff _ _ _ _ L) A))) as R.
  destruct L as (m & ins & outs & rows & _ & _ & _ & _ & _ & Y & _).
  pose proof (Retire.unique _ _ _ _ _ R Y). discriminate.
Qed.
End CsrNormalMisa.
