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
From Huma Require Import HumaDutPipelineDataPacket HumaDutPipelineFetchAllTail HumaDutPipelineFetchResponse
 HumaDutPipelineDrobTag HumaDutPipelineDrobPf HumaDutPipelineDrobPort HumaDutPipelineFetchValidBits.
From Huma Require Import HumaDutReadZero HumaDutPipelineSyncPf.
From Huma Require Import HumaDutPipelineSyncPacket HumaDutPipelineVpnChild HumaDutPipelineFetchVpn.
Module PipelineFetchRoot.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Definition mismatch:=PtwLineRecords.enabled old=true /\ ~PipelineVpnChild.addresses env s j.
Definition tail:=if LdEnable.trap old then True else
 (~mismatch /\ (PtwLineRecords.enabled old=true -> PipelineFetchAllTail.supported env s j)) /\ PipelineDataPacket.data env s j.
Definition sync:=(~mismatch /\ (PtwLineRecords.enabled old=true -> word old 89888<>64 -> PipelineFetchAllTail.supported env s j)) /\
 (StqStaMode.direct old=false -> PipelineSyncPacket.data env s j).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Hypothesis N:StqFastTypeQNoA.rv32im s (S j).
Lemma exact (P:Prop): (PtwLineRecords.enabled old=true -> PipelineFetchValidBits.addresses env s j /\ P) <->
 (~mismatch /\ (PtwLineRecords.enabled old=true -> P)).
Proof.
 split.
 - intro A. split;[intros [B C];apply C;apply (proj1 (PipelineVpnChild.reduce _ _ _ (PipelineFetchVpn.same init env s) j L E N B));exact (proj1 (A B))|intro B;exact (proj2 (A B))].
 - intros [A B] C. split;[|exact (B C)].
   apply (proj2 (PipelineVpnChild.reduce _ _ _ (PipelineFetchVpn.same init env s) j L E N C)).
   unfold PipelineVpnChild.addresses. destruct (Z.eq_dec (bitSlice (WalkNext.fetch old (Slots.slot (env(S j)))) 96 128/4096) (bitSlice (word old 235481) 0 20)) as [D|D];[exact D|exfalso;exact (A (conj C D))].
Qed.
Theorem regular:PipelineFetchAllTail.tail env s j <-> tail.
Proof.
 unfold PipelineFetchAllTail.tail,PipelineFetchAllTail.fetch,tail. fold old.
 destruct (LdEnable.trap old);[reflexivity|]. rewrite exact. reflexivity.
Qed.
Theorem synchronous:PipelineSyncPacket.sync env s j <-> sync.
Proof. unfold PipelineSyncPacket.sync,sync. fold old. rewrite exact. reflexivity. Qed.
End Trace.
End PipelineFetchRoot.
