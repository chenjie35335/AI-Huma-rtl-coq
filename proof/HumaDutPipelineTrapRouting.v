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
From Huma Require Import HumaDutPipelineTrapBefore HumaDutPc HumaDutModeNextDut.
Module PipelineTrapRouting.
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
Definition vector:=if ModeNextRef.delegated mode (word old 235492) (ModeNextTrap.cause old)
 then word old 235477 else word old 235475.
Definition valid:=mode=3 ->
 (tag=2 -> TrapCases.fired (word old 235492) 8=false) /\
 (ModeNextTrap.bypass tag=true -> TrapCases.fired (word old 235492) (ModeNextTrap.cause old)=false).
Definition report:=valid /\ vector mod 4=0 /\ (tag<>2048 -> EpcStep.even old) /\
 PipelineTrapBefore.cause env s j /\ PipelineTrapBefore.value env s j /\ Seip.stable (env j) old.
Lemma allowed:valid <-> ~ecall old /\ ~mdeleg old.
Proof.
 unfold valid,ecall,mdeleg,KnownMismatch.machine. fold tag mode.
 split.
 - intro H. split.
   + intros (A&B&C). specialize (H B). specialize (proj1 H A). congruence.
   + intros (A&B&C). specialize (H A). specialize (proj2 H B). congruence.
 - intros [C D] M. split.
   + intro A. destruct (TrapCases.fired (word old 235492) 8) eqn:F;[exfalso;apply C;auto|reflexivity].
   + intro A. destruct (TrapCases.fired (word old 235492) (ModeNextTrap.cause old)) eqn:F;[exfalso;apply D;auto|reflexivity].
Qed.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis I:CsrIrq.taken old=false.
Hypothesis Y:CsrIrq.synchronous old=true.
Hypothesis G:DutTrace.guarded old (nth 113 assert_ports (0,0)).
Lemma select:valid -> PipelineEventBefore.sync_vector old=vector.
Proof.
 intro V. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 pose proof (proj1 (TrapAgreement.on_trace _ _ _ _ P) G (proj1 (proj2 E))) as M.
 destruct (ModeNextTrap.possible d old H I Y M) as [A B].
 pose proof (proj1 (PhysicalPc.get _ _ H 235493 2 848 852 ltac:(vm_compute;auto))) as R.
 change (0<=mode<4) in R.
 unfold PipelineEventBefore.sync_vector,PipelineEventBefore.vector,vector.
 rewrite (ModeNextTrap.classification _ _ _ A B R).
 unfold ModeNextTrap.to_s,ModeNextRef.delegated. fold tag mode (ModeNextTrap.cause old).
 destruct (Z.ltb_spec mode 3) as [U|U].
 - cbn [orb andb]. destruct (TrapCases.fired _ _);reflexivity.
 - cbn [orb andb]. destruct (ModeNextTrap.bypass tag) eqn:F;[|reflexivity].
   cbn [andb]. destruct (TrapCases.fired _ _) eqn:Z;[exfalso;exact (diff_true_false (eq_trans (eq_sym Z) (proj2 (V ltac:(lia)) F)))|reflexivity].
Qed.
Theorem exact:PipelineTrapBefore.report env s j <-> report.
Proof.
 unfold PipelineTrapBefore.report,report. fold old.
 split.
 - intros (A&B&C&D&Z). pose proof (proj2 allowed (conj A B)) as V.
   rewrite (select V) in C. exact (conj V (conj C (conj (fun _=>D) Z))).
 - intros (V&C&D&Z&Q&W). rewrite (select V).
   destruct (proj1 allowed V) as [A B]. refine (conj A (conj B (conj C (conj _ (conj Z (conj Q W)))))).
   destruct (Z.eq_dec tag 2048) as [F|F];[|exact (D F)].
   unfold PipelineTrapBefore.value in Q. fold old tag in Q. rewrite F in Q.
   change (FtqPcRead.pc old=0) in Q. unfold EpcStep.even. rewrite Q. reflexivity.
Qed.
End Step.
End PipelineTrapRouting.
