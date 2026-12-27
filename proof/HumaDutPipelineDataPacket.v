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
From Huma Require Import HumaDutPipelineTrapBefore HumaDutPipelineWalkReport HumaDutPipelineWalkRequest
 HumaDutPipelineFetchFault HumaDutPipelineFetchExact HumaDutPipelineDataExact HumaDutPipelineTrapDecode
 HumaDutPtwNextLineRecords HumaDutLdOther HumaDutLdClass HumaDutPipelineSv32Load HumaDutPipelineSv32Store HumaDutStqStaMode.
From Huma Require Import HumaDutPipelineTrapStepPulse HumaDutPipelineTrapRecords HumaDutWalkNext
 HumaDutWalkNextPa HumaDutPtwNextRefFault HumaDutFetchValid.
From Huma Require Import HumaDutPipelineTrapBackReduced HumaDutPipelineTrapStepRecords HumaDutPipelineTrapStepFault.
From Huma Require Import HumaDutPipelineSyncGap HumaDutPipelineIllegalGap HumaDutPipelineIllegalCause
 HumaDutPipelineTrapStepPage HumaDutPipelineTrapDiag HumaDutPipelineFetchBypass.
From Huma Require Import HumaDutPipelineDrobNonzero HumaDutPipelineDportNonzero
 HumaDutPtwNextDrobHistory HumaDutPtwNextDport HumaDutPtwNextAligned HumaDutPtwNextObserved
 HumaDutPipelineFetchPage HumaDutPipelineSyncFetch HumaDutPipelineMajorRetired HumaDutRetire
 HumaDutMatchPath HumaDutPtwNextRefFault HumaDutPtwNextLineRecords HumaDutPipelineClosure.
Module PipelineDataPacket.
Import Bus PipelineTrapStepRecords PipelineTrapSimple.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let tag:=word old 89888.
Let z:=WalkNext.data old i.
Let v:=PipelineDataEffective.address env s j.
Let table:=PtwRefFault.table (PipelineDataExact.root old i).
Definition addresses:= bitSlice z 97 129=PipelineDataExact.upper old v /\
 (table=true -> bitSlice z 32 64=PipelineDataExact.lower old i v).
Definition data:=if StqStaMode.direct old then True else
 ((StqProtocol.stores (LoadHistory.key x)=true -> PipelineSv32Store.permit old i=true) /\
 (LoadHistory.loads (LoadHistory.key x)=true -> PipelineSv32Load.permit old i=true)) /\
 (StqProtocol.stores (LoadHistory.key x)=true \/ LoadHistory.loads (LoadHistory.key x)=true -> addresses).
Definition tail:=if LdEnable.trap old then True else PipelineFetchPage.fetch env s j /\ data.
Definition fault:=page s j -> ~mdeleg old /\ PipelineSyncFetch.access env s j /\
 PipelineTrapDiag.written env s j=Some v /\ z<>0 /\ addresses.
Definition sync:=(PtwLineRecords.enabled old=true ->
 PipelineFetchReport.accepts old i=negb (tag=?64) /\ levels old i /\ (tag<>64 -> PipelineFetchPage.matches env s j)) /\
 (StqStaMode.direct old=false -> fault).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Lemma packet:z<>0 -> exists r a,PtwAligned.consistent z r a.
Proof.
 intro NZ. pose proof (DutEdge.previous _ _ _ _ L) as P.
 assert (J:(0<j)%nat).
 { destruct j;[|lia]. destruct E as [_ [X _]].
   destruct L as (k & ins & outs & rows & _ & _ & _ & _ & _ & Z & _).
   discriminate (Retire.unique _ _ _ _ _ X Z). }
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 destruct (PipelineDrobNonzero.origin _ _ _ _ _ P J I NZ) as (k&c&K&C&O).
 pose proof (PtwDrobHistory.delivered _ _ _ _ _ _ _ P I O) as W. fold i old z in W.
 rewrite W in NZ |- *.
 destruct (PipelineDportNonzero.packet _ _ _ _ _ (MatchPath.earlier _ _ _ _ k P ltac:(lia)) (proj1 K) C NZ)
   as (t&_&R). eauto.
Qed.
Lemma report:PipelineDataExact.report old i v <-> z<>0 /\ addresses.
Proof.
 unfold PipelineDataExact.report,addresses. fold z table.
 split.
 - intros (A&B&C). split;[intro X;rewrite X in A;discriminate|].
   split;[exact B|intro T;exact (proj2 (C T))].
 - intros (N&B&C). destruct (packet N) as (r&a&H&_&D&_). split;[exact H|]. split;[exact B|].
   intro T. split;[|exact (C T)]. rewrite D.
   unfold table,PtwRefFault.table in T. rewrite !andb_true_iff in T.
   change (Z.b2z (HumaWalkChecker.dut_descend (PipelineDataExact.root old i))=1).
   rewrite (proj1 (proj1 T)). reflexivity.
Qed.
Lemma normal:PipelineMajorRetired.data env s j <-> data.
Proof.
 unfold PipelineMajorRetired.data,data. fold old i x v.
 destruct (StqStaMode.direct old) eqn:D;[reflexivity|].
 rewrite report. split.
 - intros [P R]. split;[exact P|intro M;exact (proj2 (R M))].
 - intros [[S0 L0] R]. split;[auto|]. intro M. split;[|exact (R M)].
   intro W. unfold z in W. destruct M as [M|M].
   + specialize (S0 M). unfold PipelineSv32Store.permit in S0. rewrite D,W in S0. discriminate.
   + specialize (L0 M). unfold PipelineSv32Load.permit in L0. rewrite D,W in L0. discriminate.
Qed.
Lemma regular:PipelineFetchPage.tail env s j <-> tail.
Proof.
 unfold PipelineFetchPage.tail,tail. fold old.
 destruct (LdEnable.trap old);[reflexivity|]. rewrite normal. reflexivity.
Qed.
Lemma synchronous:PipelineFetchPage.sync env s j <-> sync.
Proof.
 unfold PipelineFetchPage.sync,sync,fault,PipelineSyncFetch.data,PipelineSyncFetch.address.
 fold old i v. rewrite report. reflexivity.
Qed.
End Trace.
End PipelineDataPacket.
