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
From Huma Require Import HumaDutSeip HumaDutIrqCapture HumaDutIrqPack HumaDutIrqBits HumaDutWbBase.
Module CsrNormalInject.
Import IrqBits IrqPack.
Definition writes old a b := CsrReadonly.write old a || CsrReadonly.write old b.
Definition mie old :=
  if writes old 0x304 0x104 then word old 57341 else word old 235486.
Definition raw old :=
  if writes old 0x344 0x144 then word old 57354 else word old 235487.
Definition packed x b := parts (parts 0 (grp (Z.b2z b)) 22 4)
  (parts (grp (piece x 5)) (parts (piece x 1) 0 1 1) 4 2) 26 6.
Definition mip pins old :=
  packed (raw old) (if flag pins 6 then flag pins 5 else Z.testbit (raw old) 9).
Lemma bound x b : 0 <= packed x b < 2^32.
Proof.
  unfold packed,piece. destruct b,(Z.testbit x 5),(Z.testbit x 1);vm_compute;repeat constructor;discriminate.
Qed.
Lemma projected d st : observed d st ->
  ev d st Seip.post = value 32 (packed (word st 323663) (flag st 323661)).
Proof.
  intro H. pose proof (tap_bit d st H 323661 339 180 ltac:(vm_compute;auto)) as Q.
  unfold Seip.post,packed,group,pair,grp.
  repeat match goal with
  | |- ev _ _ _ = value _ (parts _ _ ?w ?n) =>
      refine (join_value d st w n _ _ _ _ ltac:(lia) ltac:(lia) _ _)
  | |- ev _ _ _ = value _ (piece _ _) =>
      apply (one _ _ H);[vm_compute;auto|lia|lia]
  | |- ev _ _ _ = value _ (Z.b2z _) => exact Q
  | |- ev _ _ _ = value _ 0 => reflexivity
  end.
Qed.
Section Circuit.
Variables d old:State.
Hypothesis H:observed d old.
Lemma gate k n a r z :
  row_at cells 306 n = Some (eqn k (VExprBinOp VBinBAnd (node 57254) (node a))) ->
  row_at cells 8 r = Some (eqn a (test (node 235494) (RV.lit 12 z))) ->
  0 <= z < 2^12 -> PhysicalGuard.read d old k (CsrReadonly.write old z).
Proof.
  intros X Y Z0. exact (gate_and d old H k 306 n 57254 a _ _ X
    (tap_bit _ _ H 57254 302 524 ltac:(vm_compute;auto))
    (CsrReadonly.select _ _ H _ _ _ Y Z0)).
Qed.
Lemma captured38 st : DutEdge.updates d old st -> word st 232786 = mie old.
Proof.
  intro U.
  pose proof (gate_or d old H 57333 309 65 57273 57306 _ _ ltac:(vm_compute;reflexivity)
    (gate 57273 235 57272 938 0x304 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia))
    (gate 57306 251 57305 954 0x104 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia))) as G.
  pose proof (PhysicalPc.get _ _ H 235486 32 848 845 ltac:(vm_compute;auto)) as Q.
  pose proof (CsrReadonly.passthrough d old H 323704 912 235486 _ ltac:(vm_compute;reflexivity) Q) as Y.
  pose proof (LoadLogic.mux d old H 323703 334 20 32 57333 (node 57341) (node 323704) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) G (PhysicalPc.get _ _ H 57341 32 329 458 ltac:(vm_compute;auto)) Y) as M.
  exact (CsrReadonly.sample d old H st 232786 32 323703 846 820 334 20 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) M).
Qed.
Lemma raw37 : word old 323663 = raw old.
Proof.
  pose proof (gate_or d old H 57346 309 68 57275 57308 _ _ ltac:(vm_compute;reflexivity)
    (gate 57275 236 57274 939 0x344 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia))
    (gate 57308 252 57307 955 0x144 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia))) as G.
  pose proof (PhysicalPc.get _ _ H 235487 32 848 846 ltac:(vm_compute;auto)) as Q.
  pose proof (CsrReadonly.passthrough d old H 323664 905 235487 _ ltac:(vm_compute;reflexivity) Q) as Y.
  apply (CsrWrite.same d old).
  exact (LoadLogic.mux d old H 323663 334 21 32 57346 (node 57354) (node 323664) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) G (PhysicalPc.get _ _ H 57354 32 329 460 ltac:(vm_compute;auto)) Y).
Qed.
End Circuit.
Lemma captured37 start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  word st 232787 = mip (env j) old.
Proof.
  intros L old st. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  pose proof (Seip.inject _ _ _ _ (DutEdge.previous _ _ _ _ L)) as I. fold old in I.
  assert (R : row_at cells 846 821 = Some (RV.Eqn 232787 32 true None (RV.resize 32 Seip.post)))
    by (vm_compute;reflexivity).
  pose proof (U _ _ _ R eq_refl eq_refl _
    (resize_same d old 32 _ _ ltac:(lia) (bound _ _) (projected d old H))) as Z0.
  cbn [RV.lhs] in Z0. fold st in Z0. unfold word at 1. rewrite Z0.
  change (packed (word old 323663) (flag old 323661) = mip (env j) old).
  rewrite I,(raw37 d old H). reflexivity.
Qed.
End CsrNormalInject.
