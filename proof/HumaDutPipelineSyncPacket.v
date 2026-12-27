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
Module PipelineSyncPacket.
Import Bus PipelineTrapStepRecords PipelineTrapSimple.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let tag:=word old 89888.
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Definition data:=page s j -> ~mdeleg old /\ PipelineSyncFetch.access env s j /\
 PipelineTrapDiag.written env s j=Some (PipelineDataEffective.address env s j) /\ PipelineDataPacket.addresses env s j.
Definition sync:=(PtwLineRecords.enabled old=true ->
 PipelineFetchValidBits.addresses env s j /\ (tag<>64 -> PipelineFetchAllTail.supported env s j)) /\
 (StqStaMode.direct old=false -> data).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis I:CsrIrq.taken old=false.
Hypothesis Y:CsrIrq.synchronous old=true.
Hypothesis G:DutTrace.guarded old (nth 113 assert_ports (0,0)).
Lemma nonzero:StqStaMode.direct old=false -> page s j -> WalkNext.data old i<>0.
Proof.
 intros D Pg. destruct (PipelineDrobPf.written _ _ _ _ L E N Y Pg) as (t&m&k&c&O&Ch).
 pose proof (PipelineDrobPort.packet _ _ _ _ _ _ _ _ L N D O Ch) as X.
 pose proof (PipelineDrobTag.same _ _ _ _ L E N Y Pg) as A.
 pose proof (PtwDrobHistory.delivered _ _ _ _ _ k (ReadZero.id (PtwDport.result c))
   (DutEdge.previous _ _ _ _ L) (proj1 (Slots.on_trace _ _ _ _ L)) (conj A (proj2 (proj2 Ch)))) as Z.
 exact (fun B=>X (eq_trans (eq_sym Z) B)).
Qed.
Lemma clear: (StqStaMode.direct old=false -> PipelineDataPacket.fault env s j) <->
 (StqStaMode.direct old=false -> data).
Proof.
 split;intros R D Pg.
 - destruct (R D Pg) as (A&B&C&_&F). exact (conj A (conj B (conj C F))).
 - destruct (R D Pg) as (A&B&C&F). exact (conj A (conj B (conj C (conj (nonzero D Pg) F)))).
Qed.
Lemma fetch_fault:(StqStaMode.direct old=false -> data) -> FetchValid.fault old i=(tag=?64).
Proof.
 intro R. destruct (Z.eq_dec tag 16) as [A|A];[|destruct (Z.eq_dec tag 32) as [B|B]].
 3:exact (PipelineTrapStepPulse.fault _ _ _ _ L E N I Y G A B).
 all:assert (Pg:page s j) by (unfold page;fold old tag;auto).
 all:destruct (StqStaMode.direct old) eqn:D;
 [exfalso;exact (PipelineSyncPf.direct _ _ _ _ L E N I Y D Pg)|].
 all:destruct (R eq_refl Pg) as (_&Access&_);unfold PipelineSyncFetch.access in Access;fold old tag i x in Access.
 all:first [rewrite A in Access |- *|rewrite B in Access |- *];cbn [Z.eqb Pos.eqb] in Access |- *;
   destruct Access as [Op _];destruct (FetchValid.fault old i) eqn:F;[|reflexivity].
 all:assert (NZ:x<>0) by (intro Z;rewrite Z in Op;discriminate).
 all:assert (Bad:x=19) by exact (PipelineTrapStepFault.nop _ _ _ _ L E N F NZ).
 all:rewrite Bad in Op;discriminate.
Qed.
Theorem exact: PipelineFetchAllTail.sync env s j <-> sync.
Proof.
 unfold PipelineFetchAllTail.sync,sync. fold old i tag. rewrite clear.
 split;intros [K R];split;try exact R;intro On;specialize (K On).
 - destruct K as (A&_&V). split;[exact A|]. intro M.
   rewrite (fetch_fault R),(proj2 (Z.eqb_neq _ _) M) in V. exact V.
 - destruct K as [A V]. split;[exact A|]. split;[intro;exact (PipelineFetchResponse.nonzero _ _ _ _ L E N0 On)|].
   rewrite (fetch_fault R). destruct (Z.eqb_spec tag 64);[reflexivity|apply V;assumption].
Qed.
End Trace.
End PipelineSyncPacket.
