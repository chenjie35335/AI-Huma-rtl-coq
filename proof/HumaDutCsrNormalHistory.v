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
From Huma Require Import HumaDutCsrNormalBuffer HumaDutCsrNormalPort HumaDutInput.
Module CsrNormalHistory.
Import CsrNormalBuffer CsrNormalPort.
Fixpoint last (s:nat->IFF) (k:nat) : nat :=
  match k with
  | O => O
  | S j => if issue (fst (s j)) then j else last s j
  end.
Definition packet (s:nat->IFF) k := fst (s (last s k)).
Lemma past start env snapshots k :
  DutTrace.legal start env snapshots k ->
  (k<>O)%nat ->
  let old := fst (snapshots k) in let ex := packet snapshots k in
  valid old = true ->
  (last snapshots k < k)%nat /\ issue ex = true /\ payload ex old.
Proof.
  induction k as [|j IH];[intros L X;contradiction|].
  intros L _ old ex V.
  pose proof (DutEdge.previous _ _ _ _ L) as P.
  destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  destruct (DutInput.at_edge _ _ _ _ P) as [d' [H' [A D]]].
  destruct (D _ _ _ Retire.reset_row) as [z [B Z0]].
  change (0<=z<2) in B. change (sfind 2 (env j) = value 1 z) in Z0.
  assert (T : exists b, z=Z.b2z b).
  { assert (z=0 \/ z=1) as [-> | ->] by lia; [exists false|exists true];reflexivity. }
  destruct T as [b ->].
  assert (R : PhysicalGuard.read d' (fst (snapshots j)) 2 b)
    by exact (eq_trans (A _ _ _ Retire.reset_row) Z0).
  destruct (CsrNormalBuffer.path d' _ H' d old _ H U R V) as [-> W].
  assert (N:j<>O).
  { intro X. subst j. destruct L as (m & ins & outs & rows & _ & _ & _ & _ & _ & [_ E] & _).
    change (sfind 2 (env O) = value 1 0) in E. rewrite E in Z0. discriminate Z0. }
  unfold ex,packet. cbn [last]. destruct (issue (fst (snapshots j))) eqn:F.
  - exact (conj (Nat.lt_succ_diag_r _) (conj F W)).
  - destruct W as [Q [Xa [Xb Xc]]]. destruct (IH P N Q) as (Lt & I & Ya & Yb & Yc).
    split;[lia|]. split;[exact I|]. unfold payload. now rewrite Xa,Xb,Xc.
Qed.
Theorem trace start env snapshots k a :
  DutTrace.legal start env snapshots (S k) ->
  let old := fst (snapshots k) in let st := fst (snapshots (S k)) in
  let ex := packet snapshots k in
  PhysicalGuard.active st -> CsrReadonly.write old a = true ->
  (last snapshots k < k)%nat /\ issue ex = true /\ idx ex = a /\
    ctrl old = op ex /\ operand old = src ex.
Proof.
  intros L old st ex A W. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H _]].
  unfold CsrReadonly.write in W. rewrite (BankRead.grant_value d old H) in W.
  rewrite !andb_true_iff,Z.eqb_eq in W. destruct W as [[_ V] X].
  assert (N:k<>O).
  { intro Q. subst k. pose proof (proj1 (proj2 (proj1 (EdgeRetire.active_iff _ _ _ _ L) A))) as R.
    destruct L as (m & ins & outs & rows & _ & _ & _ & _ & _ & Y & _).
    pose proof (Retire.unique _ _ _ _ _ R Y). discriminate. }
  destruct (past _ _ _ _ (DutEdge.previous _ _ _ _ L) N V) as [J [I [C [D Z0]]]].
  exact (conj J (conj I (conj (eq_trans (eq_sym Z0) X) (conj C D)))).
Qed.
End CsrNormalHistory.
