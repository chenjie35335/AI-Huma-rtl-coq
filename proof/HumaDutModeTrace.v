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
From Huma Require Import HumaDutModeDut.
Import ModeDut.
Module ModeTrace.
Definition xport k n := row_at inputs 7 n =
  Some (RV.Eqn k 2 false None (RV.resize 2 (RV.lit 1 0))).
Theorem privilege start env snapshots k :
  DutTrace.legal start env snapshots k ->
  let st := fst (snapshots k) in word st 323846 = next_mode st.
Proof.
  intros L st. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [I D]]].
  assert (X : forall k n, xport k n -> exists x, good d st 2 (node k) x).
  { intros u n T. destruct (D _ _ _ T) as [v [B V]]. exists v. split;[exact B|exact (eq_trans (I _ _ _ T) V)]. }
  destruct (X 379676 1330%nat ltac:(vm_compute;reflexivity)) as [a A].
  destruct (X 379677 1331%nat ltac:(vm_compute;reflexivity)) as [b B].
  destruct (X 379678 1332%nat ltac:(vm_compute;reflexivity)) as [c C].
  destruct (X 379679 1333%nat ltac:(vm_compute;reflexivity)) as [e E].
  destruct (X 379680 1334%nat ltac:(vm_compute;reflexivity)) as [f F].
  exact (path d st H _ _ _ _ _ A B C E F (X 379681 1335%nat ltac:(vm_compute;reflexivity))).
Qed.
Theorem captured start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  word st 232776 = TrapLogic.mode old /\
  word st 232789 = next_mode old /\ word st 232778 = word old 235490.
Proof.
  intros L old st. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  pose proof (EdgeRetire.capture _ _ _ 232776 2 235493 846 810 848 852 H U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)) as Q.
  pose proof (EdgeRetire.capture _ _ _ 232789 2 323846 846 823 381 584 H U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)) as T.
  pose proof (EdgeRetire.capture _ _ _ 232778 32 235490 846 812 848 849 H U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)) as S.
  pose proof (privilege _ _ _ _ (DutEdge.previous _ _ _ _ L)) as P.
  fold old st in Q,T,S,P. rewrite <- P. unfold TrapLogic.mode,word. now rewrite Q,T,S.
Qed.
End ModeTrace.
