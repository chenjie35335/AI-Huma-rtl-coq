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
From Huma Require Import HumaDutIrqAllow HumaDutModeTrace HumaDutIrqWinner HumaDutIrqWindow HumaDutReclaim.
From Huma Require Import HumaDutStatusBits HumaCsrChecker.
Import StatusBits.
Local Open Scope Z_scope.
From Huma Require Import HumaDutStatusData.
Import StatusData.
From Huma Require Import HumaDutStatusGate.
From Huma Require Import HumaDutPipelineTrapBank HumaDutPipelineTrapFields HumaDutModeNextRef HumaDutModeNextTrap HumaDutStatusRef HumaDutStatusDut HumaDutCsrNormalStatus.
From Huma Require Import HumaDutPipelineTrapStatus HumaDutPipelineTrapEvent HumaDutPipelineTrapTarget HumaDutTrapNextAdmits
 HumaDutTrapNextEpc HumaDutTrapNextReplay HumaDutPipelineSeipPassive HumaDutCsrPathExact HumaDutModeNextCause
 HumaDutFrontRetired HumaDutFrontTranslation HumaDutRefinement HumaDutWalkNextMode HumaDutFenceNextFetch
 HumaDutMatchRobPath HumaDutStqFastTypeQNoA HumaDutSequential HumaDutCsrNormalPins.
From Huma Require Import HumaDutPipelineTrapCheck HumaDutPipelineTrapCause
 HumaDutPipelineTrapFault HumaDutPipelineIrqAdmits HumaDutTrapLogic HumaDutTrapCases.
From Huma Require Import HumaDutPipelineTrapDetail.
From Huma Require Import HumaDutPipelineTrapDecision HumaDutKnownMismatch HumaDutPipelineTrapValue HumaDutFtqPcRead HumaDutEpcStep.
From Huma Require Import HumaDutPipelineTrapSimple HumaDutPipelineDataEffective
 HumaDutPipelineEcallExclude HumaDutPipelineTrapAddress HumaDutPipelineTrapFault
 HumaDutLoadDecode HumaDutEdgeRetire HumaDutStqFastTypeQNoA.
From Huma Require Import HumaDutPipelineTrapReport HumaDutPipelineDataCause HumaDutPipelineEcallCause
 HumaDutPipelineTrapOrigin HumaDutPipelineTrapDecode HumaDutPipelineFetchReport HumaDutPipelineZicsrPermit
 HumaDutPipelineAccess HumaDutPipelineSv32Store HumaDutPipelineSv32Load HumaDutGprOrigin HumaDutGprOriginMatch
 HumaDutLoadHistory HumaDutStqProtocol HumaDutFaultFetch HumaDutPipelineTrapFence.
From Huma Require Import HumaDutPipelineTrapIllegal.
From Huma Require Import HumaDutPipelineTrapTop HumaDutModeNextDut HumaDutVector HumaDutSeip
 HumaDutRobDoneSpan HumaDutNpcRob HumaDutCsrPathCommand HumaDutCsrPathExact HumaDutPipelineTrapTarget.
Module PipelineEventBefore.
Definition vector old (machine:bool):=if machine then word old 235475 else word old 235477.
Definition sync_vector old:=vector old
 (ModeNextDut.machine (word old 89888) (word old 235492) (TrapLogic.mode old)).
Definition irq_vector old:=vector old (HumaCsr.any (IrqSources.mg old)).
Definition interrupt pins old:=IrqSources.domain old=true /\ irq_vector old mod 4<2 /\
 FtqPcRead.pc old mod 2=0 /\ Seip.stable pins old.
Definition terminal pins old i:=RobSpan.count old=S i -> Seip.stable pins old.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Lemma required:CsrPathExact.required env s j i <-> terminal (env j) old i.
Proof.
 pose proof (TrapNextAdmits.past _ _ _ _ _ L E) as J.
 unfold CsrPathExact.required,CsrPathExact.stable,terminal,Seip.stable,old.
 destruct j as [|k];[contradiction|].
 rewrite (CsrPathCommand.history _ _ _ _ (DutEdge.previous _ _ _ _ L)). reflexivity.
Qed.
Lemma irq:CsrIrq.taken old=true ->
 (~PipelineTrapTop.irq_gap (env j) old <-> interrupt (env j) old).
Proof.
 intro T. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 unfold PipelineTrapTop.irq_gap,interrupt,Vector.tv,irq_vector,vector,Seip.stable.
 rewrite (IrqTarget.machine d old H T),(proj1 (IrqSources.pending d old H
    (proj1 (IrqWindow.event _ _ _ _ i L E)))).
 split.
 - intro No. split.
   + apply not_false_iff_true. intro X. apply No;now left.
   + split.
     * apply Z.nle_gt. intro X. apply No;right;left;lia.
     * split.
       -- destruct (Z.eq_dec (FtqPcRead.pc old mod 2) 0);[assumption|].
          exfalso;apply No;right;right;now left.
       -- intro X. destruct (Bool.bool_dec (flag (env j) 5) (Z.testbit (word old 235487) 9));[assumption|].
          exfalso;apply No;right;right;right;auto.
 - intros (D&V&P&S0) [X|[X|[X|[G X]]]];[congruence|lia|contradiction|exact (X (S0 G))].
Qed.
Lemma target:CsrIrq.taken old=false ->
 (PipelineTrapTarget.direct s j <-> sync_vector old mod 4=0).
Proof.
 intro T. rewrite <-(PipelineTrapTarget.history _ _ _ _ L E).
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 unfold Vector.direct,Vector.tv. fold old. rewrite (ModeNextDut.route d old H T). reflexivity.
Qed.
Lemma sync:CsrIrq.synchronous old=true ->
 (~KnownMismatch.seip env s j i <-> Seip.stable (env j) old).
Proof.
 intro T. rewrite <-KnownMismatch.seip_iff,required.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 assert (B:LdEnable.trap old=true) by (unfold LdEnable.trap;now rewrite T,orb_true_r).
 pose proof (ModeEvent.flush d old H B) as F. unfold flag in F. apply Z.eqb_eq in F.
 assert (C:RobSpan.count old=1%nat).
 { unfold RobSpan.count. rewrite (NpcRob.flush_mask d old H ltac:(lia)). reflexivity. }
 pose proof (proj1 (proj2 (RobSpan.spec d old H) i) (proj2 (proj2 E))) as J.
 unfold terminal. split;[intro S0;apply S0;lia|auto].
Qed.
End Step.
End PipelineEventBefore.
