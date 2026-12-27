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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutFetchLine.

From Huma Require Import HumaDutSeqFetch HumaDutPclenShared HumaDutMatchSource
 HumaDutMatchFtqRead HumaDutMatchFtqOrigin HumaDutMatchFront HumaDutStq
 HumaDutNpcTrace HumaDutGprOrigin HumaDutGprOriginCert HumaDutGprCommit
 HumaDutGprSplit HumaDutGprTrace HumaDutNoWriteTrace HumaDutNoWrite HumaDutWb
 HumaDutGprAddr HumaDutGprData HumaDutRobFlags HumaDutRetire HumaDutCsrIrq
 HumaDutRobMask HumaDutReadTrace HumaDutStqProtocol HumaDutChecker HumaDutMatchReplay.

From Huma Require Import HumaDutSequential HumaDutGprPermit HumaDutGprOriginLink HumaDutGprOriginMatch.


From Huma Require Import HumaDutGrant HumaDutBankRead HumaDutCsrRead HumaDutLdEnable
 HumaDutModeNext HumaDutModeNextFlush HumaDutModeStep HumaDutTrapAgreement HumaDutTrapCases HumaDutCsrTrace HumaDutCsrRoute HumaDutCsrSlots0 HumaDutCsr HumaDutModePolicy HumaDutCsrNormalMasks HumaDutCsrNormalFinal HumaDutCsrNormalInject HumaDutModeEvent HumaDutCsrAlias HumaDutBankRef HumaDutCsrReadonly HumaDutCsrSlots1 HumaDutCsrCommands HumaDutTransactions HumaDutCsrNormalMisaLink HumaDutCsrNormalPins HumaDutCsrSlots2 HumaDutCsrSlots3 HumaDutCsrSlots4 HumaDutStoreRetirement HumaDutFenceNextEntry HumaDutFenceNextDenied HumaDutFence.
From Huma Require Import HumaDutFenceNextSlot HumaDutNormalBank HumaDutCsrPathExact HumaDutPipelineSeipPassive.
From Huma Require Import HumaDutPipelineFenceCsr HumaDutPipelineWidth HumaDutFenceNextControl
 HumaDutRobDoneGrant HumaDutRobDoneSpan HumaDutWbBase HumaDutSeip HumaDutStqFastTypeQNoA.
From Huma Require Import HumaDutPipelineFenceBank HumaDutPipelinePassiveBank
 HumaDutFenceNextFetch HumaDutCsrPathDenied.
From Huma Require Import HumaDutPipelineReturnHead HumaDutModeNextLegal HumaDutLdStep
 HumaDutCsrPrecise HumaDutCsrNormalStatus HumaDutCsrNormalDut HumaDutCsrNormalStep
 HumaDutStatusBits HumaDutStatusRef HumaDutTrapNextReplay HumaDutTrapLogic HumaDutModeDut.
Import StatusBits PhysicalEvent CsrRoute.
Local Open Scope Z_scope.
From Huma Require Import HumaDutPipelineReturnRef.
Module PipelineReturnBits.
Import PipelineReturnRef.
Definition agrees (m:bool) x:=Z.testbit x 17=false \/ (m=true /\ StatusBits.field x 11 2=3).
Definition hardware (m:bool) x:=
 if m then machine x 0 1 (StatusBits.field x 7 1) else supervisor x 0 1 (StatusBits.field x 5 1).
Definition reference (m:bool) x:=if m then mword x else sword x.
Local Ltac reduce_bits :=
  repeat match goal with
  | |- context [Z.testbit (parts ?a ?b ?w ?n) ?i] =>
    rewrite (part_bit a b w n i ltac:(vm_compute;split;discriminate || reflexivity) ltac:(vm_compute;discriminate));
    let z := eval vm_compute in (i <? n) in change (i <? n) with z;
    cbn beta iota
  | |- context [Z.testbit (StatusBits.field ?x ?o ?n) ?i] =>
    rewrite (field_bit x o n i ltac:(vm_compute;discriminate) ltac:(vm_compute;split;discriminate || reflexivity))
  end.
Lemma bit17 m x: Z.testbit (hardware m x) 17=Z.testbit (reference m x) 17 <-> agrees m x.
Proof.
 unfold hardware,reference,agrees,machine,supervisor,mword,sword.
 destruct m;cbn beta iota;reduce_bits.
 - destruct (Z.eqb_spec (StatusBits.field x 11 2) 3);reduce_bits.
   + split;[auto|intro;reflexivity].
   + change (Z.testbit x 17=false <-> Z.testbit x 17=false \/ (true=true /\ StatusBits.field x 11 2=3)). intuition congruence.
 - change (Z.testbit x 17=false <-> Z.testbit x 17=false \/ (false=true /\ StatusBits.field x 11 2=3)). intuition discriminate.
Qed.
Theorem exact m x:hardware m x=reference m x <-> agrees m x.
Proof.
 rewrite <-bit17. split;[intros ->;reflexivity|].
 intro B. apply bounded.
 - destruct m;[apply (bound _ _ 24 8)|apply (bound _ _ 26 6)];lia.
 - destruct m;apply (bound _ _ 14 18);lia.
 - intro i. destruct (Nat.eq_dec i 17) as [->|N];[intro;exact B|].
   clear B. unfold hardware,reference,machine,supervisor,mword,sword.
   destruct m;cbn beta iota;do 32 (destruct i;[intro;first [exact (False_rect _ (N eq_refl))|status_bit]|]);lia.
Qed.
End PipelineReturnBits.
