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
Module Grant.
Import TrapCases TrapPriority RobFlags.
Definition test_grant k p ill irq flush :=
  Bool.eqb (fired (select k p ill irq flush) 8)
    ((k =? 7) && flush && negb (rob k p ill irq flush)).
Definition cases k p := all (fun ill => all (fun irq => all (test_grant k p ill irq))).
Lemma checked :
  forallb (fun k => forallb (fun p => cases (Z.of_nat k) (Z.of_nat p)) (seq 0 8)) (seq 0 32) = true.
Proof. vm_compute;reflexivity. Qed.
Lemma checked_at k p : 0<=k<32 -> 0<=p<8 -> cases k p = true.
Proof.
  intros K P.
  pose proof (proj1 (forallb_forall _ _) checked (Z.to_nat k)
    (proj2 (in_seq 32 0 (Z.to_nat k)) ltac:(lia))) as X.
  pose proof (proj1 (forallb_forall _ _) X (Z.to_nat p)
    (proj2 (in_seq 8 0 (Z.to_nat p)) ltac:(lia))) as Y.
  now rewrite !Z2Nat.id in Y by lia.
Qed.
Local Opaque TrapPriority.select rob.
Lemma project k p ill irq flush :
  0<=k<32 -> 0<=p<8 ->
  fired (select k p ill irq flush) 8 =
    ((k =? 7) && flush && negb (rob k p ill irq flush)).
Proof.
  intros K P. apply Bool.eqb_true_iff.
  pose proof (checked_at _ _ K P) as Y. exact (all_apply _ (all_apply _ (all_apply _ Y ill) irq) flush).
Qed.
Definition access old := (kind old 0 =? 7) && flag old 89879 && negb (LdEnable.trap old).
Lemma grant d old : observed d old -> BankRead.grant old = access old.
Proof.
  intro H. change (fired (word old 89888) 8 = access old).
  rewrite (encoded d old H).
  rewrite project.
  - unfold access,LdEnable.trap.
    pose proof (ReadRoute.bit_value _ _ _ _ (TrapAgreement.exception d old H)) as R.
    pose proof (ReadRoute.bit_value _ _ _ _ (proj2 (CsrIrq.actual d old H))) as S.
    now rewrite <- R,S.
  - exact (proj1 (good_tap _ _ H 5 (row 0 0) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate))).
  - exact (proj1 (good_tap _ _ H 3 triple ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate))).
Qed.
Lemma disabled d old : observed d old -> access old = false -> flag old 57254 = false.
Proof. intros H A. now rewrite (BankRead.grant_value d old H),(grant d old H),A. Qed.
Lemma trapped d old : observed d old -> LdEnable.trap old = true -> flag old 57254 = false.
Proof. intros H T. apply (disabled d old H). unfold access. now rewrite T,andb_false_r. Qed.
Theorem passive start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let i := Slots.slot (env (S j)) in
  (kind old 0 <> 7 \/ LdEnable.trap old = true \/ flag old 89879 = false) ->
  BankRead.passive st i ->
  forall n, BankRead.checked n -> passes st n.
Proof.
  intros L old st i F. apply (BankRead.on_trace _ _ _ _ L).
  intros T G. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
  change (BankRead.grant old = true) in G. fold old in H. rewrite (grant d old H) in G. unfold access in G.
  rewrite !andb_true_iff,negb_true_iff,Z.eqb_eq in G. destruct F as [A|[A|A]];intuition congruence.
Qed.
End Grant.
