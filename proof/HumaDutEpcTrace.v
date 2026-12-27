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
From Huma Require Import HumaDutFtqPcRead HumaDutNpcRob HumaDutCapture HumaDutCapture0 HumaDutSlotsBank0 HumaDutInput.
Module EpcTrace.
Theorem paired start env snapshots j :
  DutTrace.legal start env snapshots j ->
  let st := fst (snapshots j) in
  word st 130106 = FtqPcRead.pc st /\ word st 130260 = FtqPcRead.pc st.
Proof.
  intros L st. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [A B]]].
  apply (FtqPcRead.read _ _ H).
  intros k p n T. unfold input_at in T.
  destruct (row_at inputs p n) as [[h w b a e]|] eqn:E;[|contradiction].
  destruct a;[contradiction|]. change (h=k) in T. subst k.
  destruct (B _ _ _ E) as [v [_ X]]. eexists. exact (eq_trans (A _ _ _ E) X).
Qed.
Theorem report start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  PhysicalGuard.active st -> LdEnable.trap old = true ->
  Slots.slot (env (S j)) = 0%nat /\ word st 104617 = word old 130106.
Proof.
  intros L old st A T. pose proof (DutEdge.previous _ _ _ _ L) as P.
  destruct (Frame.at_edge _ _ _ _ P) as [d H].
  pose proof (ModeEvent.flush d old H T) as F. apply Z.eqb_eq in F.
  pose proof (NpcRob.flush_mask d old H ltac:(lia)) as M.
  pose proof (proj2 (proj2 (proj1 (EdgeRetire.active_iff _ _ _ _ L) A))) as R.
  unfold EdgeRetire.rob_valid in R. fold old in R. rewrite M in R.
  destruct (Slots.on_trace _ _ _ _ L) as [N G].
  assert (Z0 : Slots.slot (env (S j)) = 0%nat).
  { revert R N. generalize (Slots.slot (env (S j))). intro i.
    do 8 (destruct i;[intros R N;reflexivity || discriminate R|]);lia. }
  split;[exact Z0|].
  pose proof (G _ pc_checked) as Q. unfold Bus.selected in Q. rewrite Z0 in Q.
  rewrite (Capture.previous _ _ _ _ _ _ _ L pc_ff) in Q.
  change (DutTrace.signal st 104617 32 (word old 130260)) in Q.
  destruct (paired _ _ _ _ P) as [X Y]. fold old in X,Y.
  destruct Q as [_ Q]. unfold word at 1. rewrite Q. exact (eq_trans Y (eq_sym X)).
Qed.
End EpcTrace.
