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
From Huma Require Import HumaDutGrant HumaDutSqNormal HumaDutSeqTotal HumaDutUpstream
  HumaDutChecker HumaDutPriority HumaDutLdStep HumaDutRobWrite HumaDutWalkTrace
  HumaDutFence HumaDutSafety.
From Huma Require Import HumaDutIrqFront HumaDutFetchValid HumaDutTransactions
  HumaDutWalkBank0 HumaDutWalkBank1 HumaDutWalkBank2 HumaDutReadTrace HumaDutTrapEffects.
From Huma Require Import HumaDutRetirement HumaDutModeStep HumaDutModePolicy HumaDutNoWrite HumaDutRedirectStep HumaDutDirectTrap HumaDutIrqPolicy.
From Huma Require Import HumaDutPc HumaDutModeRef HumaDutModeEvent HumaDutModeDut
  HumaDutIrqTarget HumaDutIrqVector HumaDutIrqExact HumaDutIrqSources HumaDutWbBase.
From Huma Require Import HumaDutCsrCause.
From Huma Require Import HumaDutCauseRef.
From Huma Require Import HumaDutCauseStep HumaDutIrqTval.
From Huma Require Import HumaDutIrqHold HumaDutIrqBits HumaDutIrqPack HumaDutIrqCapture HumaDutInput.
Module Seip.
Import IrqBits IrqPack.
Definition stable env old := flag env 6 = true -> flag env 5 = Z.testbit (word old 235487) 9.
Definition post := let t := single 323663 32 334 21 in
  join 32 6 (join 26 4 (RV.lit 22 0) (group (node 323661)))
    (join 6 2 (group (t 5)) (pair (t 1))).
Lemma input_bit d old env k n :
  row_at inputs 0 n = Some (RV.Eqn k 1 false None (RV.resize 1 (RV.lit 1 0))) ->
  (forall p n e, row_at inputs p n = Some e -> rd d old (RV.lhs e) = sfind (RV.lhs e) env) ->
  (forall p n e, row_at inputs p n = Some e -> DutTrace.defined env e) ->
  PhysicalGuard.read d old k (flag env k).
Proof.
  intros A I B. destruct (B _ _ _ A) as [z [Z0 X]].
  change (0<=z<2) in Z0. change (sfind k env = value 1 z) in X.
  pose proof (I _ _ _ A) as J. cbn [RV.lhs] in J.
  unfold PhysicalGuard.read,flag,word. unfold rd in J. rewrite J,X.
  assert (z=0 \/ z=1) as [->| ->] by lia;reflexivity.
Qed.
Lemma inject start env snapshots j :
  DutTrace.legal start env snapshots j ->
  let old := fst (snapshots j) in
  flag old 323661 = (if flag (env j) 6 then flag (env j) 5 else Z.testbit (word old 323663) 9).
Proof.
  intros L old. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [I B]]].
  pose proof (input_bit d old (env j) 6 5 ltac:(vm_compute;reflexivity) I B) as A.
  pose proof (input_bit d old (env j) 5 4 ltac:(vm_compute;reflexivity) I B) as C.
  pose proof (one d old H 323663 32 334 21 9 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as X.
  apply (ReadRoute.bit_value d old).
  apply (compute _ _ H 323661 1 339 180 (VExprCond (node 6) (node 5) (single 323663 32 334 21 9)) _
    ltac:(vm_compute;reflexivity)).
  unfold ev,RV.resize,RV.cast. cbn [evalExpr]. fold old. fold (ev d old). rewrite X.
  unfold ev,node. cbn [evalExpr]. unfold PhysicalGuard.read,rd in A,C. rewrite A,C.
  unfold piece. destruct (flag (env j) 6),(flag (env j) 5),(Z.testbit (word old 323663) 9);reflexivity.
Qed.
Lemma packed d st : observed d st ->
  flag st 323661 = Z.testbit (word st 323663) 9 ->
  ev d st post = value 32 (Z.land (word st 323663) 0x222).
Proof.
  intros H F. pose proof (tap_bit d st H 323661 339 180 ltac:(vm_compute;auto)) as Q.
  rewrite F in Q. rewrite <- (smask _ _ (or_intror eq_refl)).
  unfold post,sshape,group,pair,grp.
  repeat match goal with
  | |- ev _ _ _ = value _ (parts _ _ ?w ?n) =>
      refine (join_value d st w n _ _ _ _ ltac:(lia) ltac:(lia) _ _)
  | |- ev _ _ _ = value _ (piece _ _) =>
      first [exact Q|apply (one _ _ H);[vm_compute;auto|lia|lia]]
  | |- ev _ _ _ = value _ 0 => reflexivity
  end.
Qed.
Theorem captured start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  flag old 57254 = false -> stable (env j) old ->
  word st 232787 = word st 232774.
Proof.
  intros L old st G S. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  pose proof (proj2 (IrqHold.hold37 d old H G)) as Y.
  assert (W : word old 323663 = word old 235487).
  { unfold word at 1. rewrite (WbBase.observed_pin _ _ _ _ _ Y). reflexivity. }
  pose proof (inject _ _ _ _ (DutEdge.previous _ _ _ _ L)) as I. fold old in I.
  assert (J:flag old 323661 = Z.testbit (word old 323663) 9).
  { rewrite I,W. destruct (flag (env j) 6) eqn:E;[exact (S E)|reflexivity]. }
  assert (R : row_at cells 846 821 = Some (RV.Eqn 232787 32 true None (RV.resize 32 post)))
    by (vm_compute;reflexivity).
  pose proof (U _ _ _ R eq_refl eq_refl _
    (resize_same d old 32 _ _ ltac:(lia) (IrqSample.bound _ 0x222 32 ltac:(lia) eq_refl)
      (packed d old H J))) as Z0.
  cbn [RV.lhs] in Z0. fold st in Z0.
  pose proof (proj1 (IrqSample.captured _ _ _ _ L)) as X. fold old st in X.
  rewrite X. unfold word at 1. rewrite Z0,W. reflexivity.
Qed.
End Seip.
