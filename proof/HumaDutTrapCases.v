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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPc.
From Huma Require Import HumaDutTrapLogic.
From Huma Require Import HumaDutTrapPriority.
Module TrapCases.
Definition pf p := Z.testbit p 2 || Z.testbit p 1 || Z.testbit p 0.
Definition rob k p ill irq flush :=
  irq || (flush && (pf p || ill || (k =? 9) || (k =? 10))).
Definition fired x n := bitSlice x n (n+1) =? 1.
Definition csr x irq reserved :=
  irq || (fired x 1 && negb reserved) || fired x 6 || fired x 5 ||
  fired x 4 || fired x 7 || fired x 11.
Definition conflict k p ill irq flush reserved :=
  negb irq && flush &&
    (((k =? 9) && reserved) || (((k =? 14) || (k =? 15)) && (pf p || ill))).
Definition test_case k p ill irq flush reserved :=
  let x := TrapPriority.select k p ill irq flush in
  Bool.eqb (Bool.eqb (csr x irq reserved) (rob k p ill irq flush))
    (negb (conflict k p ill irq flush reserved)).
Definition all f := f true && f false.
Lemma all_apply f : all f = true -> forall b, f b = true.
Proof. unfold all. rewrite andb_true_iff. intros [X Y] [];assumption. Qed.
Definition cases k p := all (fun ill => all (fun irq => all (fun flush =>
   all (test_case k p ill irq flush)))).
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
  rewrite !Z2Nat.id in Y by lia.
  exact Y.
Qed.
Lemma specialize4 (f: bool -> bool -> bool -> bool -> bool) a b c d :
  all (fun i => all (fun j => all (fun k => all (f i j k)))) = true -> f a b c d = true.
Proof.
  intro T. exact (all_apply _ (all_apply _ (all_apply _ (all_apply _ T a) b) c) d).
Qed.
Local Opaque TrapPriority.select csr rob conflict.
Theorem exact_cases k p ill irq flush reserved :
  0<=k<32 -> 0<=p<8 ->
  Bool.eqb (csr (TrapPriority.select k p ill irq flush) irq reserved) (rob k p ill irq flush)
    = negb (conflict k p ill irq flush reserved).
Proof.
  intros K P. apply Bool.eqb_true_iff.
  exact (specialize4 (test_case k p) ill irq flush reserved (checked_at _ _ K P)).
Qed.
End TrapCases.
