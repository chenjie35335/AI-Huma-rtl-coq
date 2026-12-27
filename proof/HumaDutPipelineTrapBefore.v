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
From Huma Require Import HumaDutPipelineEventBefore HumaDutSeip.
Module PipelineTrapBefore.
Import PipelineTrapSimple.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let ok:=PipelineFetchReport.accepts old i.
Let tag:=word old 89888.
Let mode:=TrapLogic.mode old.
Definition cause:=
 if tag=?64 then ok=false else ok=true /\
 if tag=?2 then x=115 /\ (mode=0 \/ mode=1 \/ mode=3)
 else if tag=?16 then StqProtocol.stores (LoadHistory.key x)=true /\
   PipelineAccess.aligned env s j /\ PipelineSv32Store.permit old i=false
 else if tag=?32 then LoadHistory.loads (LoadHistory.key x)=true /\
   PipelineAccess.aligned env s j /\ PipelineSv32Load.permit old i=false
 else if tag=?128 then x<>1048691 /\ PipelineTrapIllegal.rejected old x
 else x=1048691.
Definition value:=
 if (tag=?2)||(tag=?64) then True
 else if (tag=?16)||(tag=?32) then PipelineTrapValue.payload old=PipelineDataEffective.address env s j
 else if tag=?128 then PipelineTrapValue.payload old=
    (if ModeNextRef.delegated mode (word old 235492) 2 then PipelineTrapValue.illegal x else 0)
 else FtqPcRead.pc old=0.
Definition report:=~ecall old /\ ~mdeleg old /\ PipelineEventBefore.sync_vector old mod 4=0 /\ EpcStep.even old /\
 cause /\ value /\ Seip.stable (env j) old.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis I:CsrIrq.taken old=false.
Hypothesis M:~PipelineIrqAdmits.missed old.
Lemma irq:word st 208728=0.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 apply (LdStep.zero d st H 208728 160 14 ltac:(vm_compute;auto)).
 rewrite (LdStep.irq d st H (proj2 (EdgeRetire.active_iff _ _ _ _ L) E)).
 exact (eq_trans (eq_sym (proj2 (IrqExact.presence_iff _ _ _ _ i L E)
   (proj2 (PipelineIrqAdmits.exact _) M))) I).
Qed.
Lemma call:(ModeNextCause.exception st=(if mode=?0 then 8 else if mode=?1 then 9 else 11) <->
 ok=true /\ x=115 /\ (mode=0 \/ mode=1 \/ mode=3)).
Proof.
 destruct (Z.eqb_spec mode 0) as [U|U].
 { pose proof (PipelineEcallCause.user _ _ _ _ L E N irq) as Y. fold old st i x ok in Y.
   unfold mode,TrapLogic.mode in *. rewrite Y. tauto. }
 destruct (Z.eqb_spec mode 1) as [V|V].
 - pose proof (PipelineEcallCause.supervisor _ _ _ _ L E N irq) as Y. fold old st i x ok in Y.
   unfold mode,TrapLogic.mode in *. rewrite Y. tauto.
 - pose proof (PipelineEcallCause.machine _ _ _ _ L E N irq) as Y. fold old st i x ok in Y.
   unfold mode,TrapLogic.mode in *. rewrite Y. tauto.
Qed.
Lemma reason:ModeNextTrap.cause old=ModeNextCause.exception st <-> cause.
Proof.
 unfold ModeNextTrap.cause,ModeNextTrap.code,cause. fold tag mode. refine (iff_trans (Z.eq_sym_iff _ _) _).
 destruct (Z.eqb_spec tag 2) as [Z|Z];[rewrite Z;exact call|].
 destruct (Z.eqb_spec tag 16) as [G|G];[rewrite G;exact (PipelineDataCause.store _ _ _ _ L E N irq)|].
 destruct (Z.eqb_spec tag 32) as [H|H];[rewrite H;exact (PipelineDataCause.load _ _ _ _ L E N irq)|].
 destruct (tag=?64);[exact (PipelineTrapDecode.instruction _ _ _ _ L E N irq)|].
 destruct (tag=?128);[exact (PipelineTrapIllegal.exact _ _ _ _ L E N irq)|
   exact (PipelineTrapDecode.breakpoint _ _ _ _ L E N irq)].
Qed.
Lemma payload:ModeNextTrap.cause old=ModeNextCause.exception st ->
 (PipelineTrapReport.value env s j <-> value).
Proof.
 intro C. unfold PipelineTrapReport.value,PipelineTrapSimple.value,value. fold old st tag. cbv zeta.
 destruct (Z.eqb_spec tag 2) as [Z|Z];[subst tag;rewrite Z;reflexivity|].
 destruct (Z.eqb_spec tag 16) as [G|G];[rewrite G;reflexivity|].
 destruct (Z.eqb_spec tag 32) as [H|H];[rewrite H;reflexivity|].
 destruct (tag=?64);[reflexivity|].
 destruct (Z.eqb_spec tag 128) as [J|J];[|reflexivity].
 assert (Q:ModeNextCause.exception st=2).
 { rewrite <-C. unfold ModeNextTrap.cause. fold tag. rewrite J. reflexivity. }
 pose proof (proj1 (PipelineTrapDecode.invalid _ _ _ _ L E N irq) Q) as [Y _].
 pose proof (eq_trans (proj1 (proj2 (PipelineTrapDecode.pins _ _ _ _ L E N irq))) Y) as W.
 pose proof (PipelineZicsrPermit.instruction _ _ _ _ L E N W) as X.
 destruct (Frame.at_edge _ _ _ _ L) as [d H0].
 pose proof (ModeNextRef.trace _ _ _ _ L) as D. cbv zeta in D. fold old st in D. fold old st i x in X.
 rewrite (ModeNextCause.reference d st H0),Q in D. rewrite D,X. reflexivity.
Qed.
Theorem exact:CsrIrq.synchronous old=true -> (PipelineTrapReport.report env s j <-> report).
Proof.
 intro Y. unfold PipelineTrapReport.report,report. fold old st i.
 rewrite (PipelineEventBefore.target _ _ _ _ L E I). unfold i. rewrite (PipelineEventBefore.sync _ _ _ _ L E Y).
 split;intros (A&B&C&D&G&V&F).
 - exact (conj A (conj B (conj C (conj D (conj (proj1 reason G) (conj (proj1 (payload G) V) F)))))).
 - pose proof (proj2 reason G) as U.
   exact (conj A (conj B (conj C (conj D (conj U (conj (proj2 (payload U) V) F)))))).
Qed.
Theorem raised:CsrIrq.synchronous old=true -> report -> flag st 99521=true.
Proof. intros Y R. exact (PipelineTrapReport.raised _ _ _ _ L (proj2 (exact Y) R)). Qed.
Theorem decision:CsrIrq.synchronous old=true -> (PipelineTrapDecision.report env s j <-> report).
Proof. intro Y. exact (iff_trans (PipelineTrapReport.exact _ _ _ _ L E N Y M) (exact Y)). Qed.
End Step.
End PipelineTrapBefore.
