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
Module PipelineSyncFetch.
Import PipelineFetchReport PipelineFetchExact PipelineTrapStepRecords PipelineTrapSimple.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let tag:=word old 89888.
Definition fetch:=PtwLineRecords.enabled old=true ->
 accepts old i=negb (tag=?64) /\ levels old i /\
 (tag<>64 -> WalkPa.physical old i=translated old i).
Definition access:=
 if tag=?16 then StqProtocol.stores (LoadHistory.key x)=true /\
   PipelineAccess.aligned env s j /\ PipelineSv32Store.permit old i=false
 else LoadHistory.loads (LoadHistory.key x)=true /\
   PipelineAccess.aligned env s j /\ PipelineSv32Load.permit old i=false.
Definition address:=PipelineDataEffective.address env s j.
Definition data:=page s j -> ~mdeleg old /\ access /\
 PipelineTrapDiag.written env s j=Some address /\ PipelineDataExact.report old i address.
Definition tail:=fetch /\ data.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis I:CsrIrq.taken old=false.
Hypothesis Y:CsrIrq.synchronous old=true.
Hypothesis G:DutTrace.guarded old (nth 113 assert_ports (0,0)).
Lemma possible:In tag [2;16;32;64;128;2048].
Proof.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 pose proof (proj1 (TrapAgreement.on_trace _ _ _ _ P) G (proj1 (proj2 E))) as M.
 exact (proj1 (ModeNextTrap.possible d old H I Y M)).
Qed.
Lemma direct:PtwLineRecords.enabled old=false -> tag<>64.
Proof.
 intros Off T.
 pose proof (proj1 (proj2 (proj2 (PipelineFetchBypass.records _ _ _ _ L E N Off)))) as F.
 rewrite (PipelineFetchExact.accepted _ _ _ _ L) in F. fold old i in F.
 pose proof (PipelineTrapStepPulse.fault _ _ _ _ L E N I Y G ltac:(fold old tag;lia) ltac:(fold old tag;lia)) as P.
 fold old i tag in P. unfold accepts in F. rewrite Off,P,T in F. discriminate.
Qed.
Lemma delegation:(tag<>128 -> ~mdeleg old) <-> (page s j -> ~mdeleg old).
Proof.
 unfold page. fold old tag. split;[intros H D;apply H;lia|].
 intros H K M. destruct M as [A B]. unfold TrapLogic.mode in A.
 assert (Off:PtwLineRecords.enabled old=false) by (unfold PtwLineRecords.enabled;apply andb_false_iff;right;rewrite A;reflexivity).
 pose proof (direct Off) as F. pose proof (proj1 B) as D.
 unfold ModeNextTrap.bypass in D. fold tag in D. rewrite !orb_true_iff,!Z.eqb_eq in D.
 exact (H ltac:(lia) (conj A B)).
Qed.
Lemma payload:(tag<>2048 -> PipelineIllegalGap.tval env s j) <->
 (page s j -> PipelineTrapDiag.written env s j=Some address).
Proof.
 unfold PipelineIllegalGap.tval,page,address. fold old tag.
 pose proof possible as V.
 destruct V as [T|[T|[T|[T|[T|[T|[]]]]]]];rewrite <-T;cbn [Z.eqb Pos.eqb orb];intuition congruence.
Qed.
Lemma reason:PipelineIllegalCause.cause_tail env s j <->
 accepts old i=negb (tag=?64) /\ (page s j -> access).
Proof.
 unfold PipelineIllegalCause.cause_tail,page,access. fold old tag i x.
 destruct (Z.eqb_spec tag 64), (Z.eqb_spec tag 16), (Z.eqb_spec tag 32);cbn [negb];intuition lia.
Qed.
Lemma front:
 (accepts old i=negb (tag=?64) /\
 (if tag=?64 then levels old i else PtwLineRecords.enabled old=true ->
    levels old i /\ WalkPa.physical old i=translated old i)) <-> fetch.
Proof.
 unfold fetch.
 destruct (PtwLineRecords.enabled old) eqn:Off.
 - destruct (Z.eqb_spec tag 64);intuition congruence.
 - pose proof (direct Off) as U. rewrite (proj2 (Z.eqb_neq _ _) U).
   unfold accepts. rewrite Off. intuition discriminate.
Qed.
Theorem exact:
 (PipelineSyncGap.tail env s j /\ PipelineTrapStepPage.report env s j <->
 tail).
Proof.
 unfold PipelineSyncGap.tail,PipelineTrapStepPage.report,tail,data,address. fold old i tag.
 rewrite reason,delegation,payload,<-front.
 unfold address. tauto.
Qed.
Lemma bypass:PtwLineRecords.enabled old=false -> (tail <-> data).
Proof. intro Off. unfold tail,fetch. rewrite Off. intuition discriminate. Qed.
Lemma closed:PtwLineRecords.enabled old=false -> ~page s j -> tail.
Proof. intros Off D. apply (proj2 (bypass Off)). intro X. contradiction. Qed.
End Trace.
End PipelineSyncFetch.
