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
Module ModePolicy.
Definition tsr old := bitSlice (word old 235490) 22 23 =? 1.
Definition machine old := TrapLogic.mode old =? 3.
Definition denied old := (TrapLogic.mode old <? 1) ||
  ((TrapLogic.mode old =? 1) && tsr old).
Definition route old st i :=
  if CsrIrq.taken old then flag old 57020 = negb (ModeRef.delegate st)
  else if CsrIrq.synchronous old then flag old 57020 = negb (flag st 66481)
  else let x := FetchLine.instruction old i in
    mret old = ((0x30200073 =? x) && machine old) /\
    sret old = ((0x10200073 =? x) && negb (denied old)).
Lemma privilege d st : observed d st ->
  flag st 74209 = (word st 232776 =? 3) /\
  flag st 73420 = ((word st 232776 <? 1) ||
    ((word st 232776 =? 1) && (bitSlice (word st 232778) 22 23 =? 1))).
Proof.
  intro H. destruct (PhysicalPc.get _ _ H 232776 2 846 810 ltac:(vm_compute;auto)) as [N X].
  change (0<=word st 232776<4) in N. unfold rd in X.
  assert (R : word st 232776=0 \/ word st 232776=1 \/ word st 232776=2 \/ word st 232776=3) by lia.
  assert (M : PhysicalGuard.read d st 74209 (word st 232776 =? 3)).
  { apply (compute _ _ H 74209 1 11 65 (test (node 232776) (RV.lit 2 3)) _ ltac:(vm_compute;reflexivity)).
    unfold test,ev,node,RV.resize,RV.cast. cbn [evalExpr]. rewrite X.
    destruct R as [-> | [-> | [-> | ->]]];reflexivity. }
  assert (S : PhysicalGuard.read d st 208616 (word st 232776 =? 1)).
  { apply (compute _ _ H 208616 1 11 67 (test (node 232776) (RV.lit 2 1)) _ ltac:(vm_compute;reflexivity)).
    unfold test,ev,node,RV.resize,RV.cast. cbn [evalExpr]. rewrite X.
    destruct R as [-> | [-> | [-> | ->]]];reflexivity. }
  assert (U : PhysicalGuard.read d st 223439 (word st 232776 <? 1)).
  { apply (compute _ _ H 223439 1 11 72 (VExprBinOp VBinLt (node 232776) (RV.lit 2 1))
      _ ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. rewrite X.
    destruct R as [-> | [-> | [-> | ->]]];reflexivity. }
  pose proof (RobFlags.bit_at _ _ H (Tap 232778 32 (Some 22) 846 812)
    ltac:(vm_compute;repeat constructor;discriminate)) as T.
  pose proof (TrapLogic.band _ _ H 223491 42 281 (node 208616)
    (tap_expr 1 (Tap 232778 32 (Some 22) 846 812)) _ _ ltac:(vm_compute;reflexivity) S T) as B.
  split;[exact (ReadRoute.bit_value _ _ _ _ M)|].
  exact (ReadRoute.bit_value _ _ _ _ (gate_or _ _ H 73420 94 948 223439 223491 _ _
    ltac:(vm_compute;reflexivity) U B)).
Qed.
Lemma reduce start env snapshots j i :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  route old st i -> ModeStep.route old st i.
Proof.
  intros L old st R. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (ModeTrace.captured _ _ _ _ L) as [P [_ S]]. fold old st in P,S.
  destruct (privilege d st H) as [X Y]. unfold ModeStep.route. now rewrite X,Y,P,S.
Qed.
End ModePolicy.
