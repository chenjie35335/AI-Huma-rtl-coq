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
From Huma Require Import HumaDutModeDut HumaDutModeTrace HumaDutModeRef HumaDutNpcRob.
Import ModeDut.
Module ModeEvent.
Import TrapCases TrapPriority RobFlags.
Definition returns k p ill irq flush :=
  let x := select k p ill irq flush in
  rob k p ill irq flush ||
  (Bool.eqb (fired x 2) (flush && (k =? 14)) && Bool.eqb (fired x 3) (flush && (k =? 15))).
Definition cases k p := all (fun ill => all (fun irq => all (returns k p ill irq))).
Lemma checked :
  forallb (fun k => forallb (fun p => cases (Z.of_nat k) (Z.of_nat p)) (seq 0 8)) (seq 0 32) = true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque TrapPriority.select rob.
Lemma checked_at k p ill irq flush : 0<=k<32 -> 0<=p<8 ->
  returns k p ill irq flush = true.
Proof.
  intros K P.
  pose proof (proj1 (forallb_forall _ _) checked (Z.to_nat k)
    (proj2 (in_seq 32 0 (Z.to_nat k)) ltac:(lia))) as X.
  pose proof (proj1 (forallb_forall _ _) X (Z.to_nat p)
    (proj2 (in_seq 8 0 (Z.to_nat p)) ltac:(lia))) as Y.
  rewrite !Z2Nat.id in Y by lia. exact (all_apply _ (all_apply _ (all_apply _ Y ill) irq) flush).
Qed.
Definition mret old := flag old 89879 && (kind old 0 =? 14).
Definition sret old := flag old 89879 && (kind old 0 =? 15).
Definition next old :=
  if LdEnable.trap old then if flag old 57020 then 3 else 1
  else if mret old then pick old 2 mpp
  else if sret old then pick old 1 spp
  else TrapLogic.mode old.
Section Circuit.
Variables d old:State.
Hypothesis H:observed d old.
Lemma normal : LdEnable.trap old = false ->
  TrapLogic.selected old 2 = mret old /\ TrapLogic.selected old 3 = sret old.
Proof.
  intro T.
  pose proof (checked_at (kind old 0) (pages old) (on old 0 12) (CsrIrq.taken old) (flag old 89879)
    (proj1 (good_tap _ _ H 5 (row 0 0) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)))
    (proj1 (good_tap _ _ H 3 triple ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)))) as Q.
  pose proof (ReadRoute.bit_value _ _ _ _ (TrapAgreement.exception d old H)) as R.
  pose proof (ReadRoute.bit_value _ _ _ _ (proj2 (CsrIrq.actual d old H))) as S.
  unfold returns in Q. unfold LdEnable.trap in T.
  rewrite <- R,S,T, <- (encoded d old H) in Q. cbn [orb] in Q.
  apply andb_true_iff in Q as [M P]. exact (conj (proj1 (Bool.eqb_true_iff _ _) M) (proj1 (Bool.eqb_true_iff _ _) P)).
Qed.
Lemma dispatch : TrapAgreement.mismatch old = false -> next_mode old = next old.
Proof.
  intro N. pose proof (TrapAgreement.agreement d old H) as A. rewrite N in A.
  change (Bool.eqb (flag old 57100) (flag old 89897) = true) in A.
  apply (proj1 (Bool.eqb_true_iff _ _)) in A.
  pose proof (ReadRoute.bit_value _ _ _ _ (gate_or _ _ H 57100 346 62 57020 57029 _ _
    ltac:(vm_compute;reflexivity) (tap_bit _ _ H 57020 343 16 ltac:(vm_compute;auto))
      (tap_bit _ _ H 57029 339 166 ltac:(vm_compute;auto)))) as C.
  rewrite C,(ReadRoute.bit_value _ _ _ _ (proj2 (CsrIrq.actual d old H))) in A.
  fold (LdEnable.trap old) in A. unfold next_mode,next.
  destruct (LdEnable.trap old) eqn:T.
  - destruct (flag old 57020),(flag old 57029);try reflexivity;discriminate A.
  - destruct (normal T) as [M S]. apply orb_false_iff in A as [X Y]. now rewrite X,Y,M,S.
Qed.
Lemma flush : LdEnable.trap old = true -> flag old 89879 = true.
Proof.
  intro T. pose proof (ReadRoute.bit_value _ _ _ _ (proj2 (CsrIrq.actual d old H))) as S.
  change (flag old 89897 = LdEnable.trap old) in S. rewrite T in S. apply Z.eqb_eq in S.
  unfold flag. rewrite (NpcRob.exception_flush d old H ltac:(lia)). reflexivity.
Qed.
End Circuit.
Theorem last start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  flag old 89879 = true -> terminal st i = true.
Proof.
  intros L N old st F. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
  apply Z.eqb_eq in F. pose proof (NpcRob.flush_mask d old H ltac:(lia)) as M.
  destruct (EdgeRetire.retired_source _ _ _ _ L) as [b [_ R]].
  fold old st in R. unfold terminal. rewrite R,M.
  do 8 (destruct i;[destruct b;reflexivity|]);lia.
Qed.
End ModeEvent.
