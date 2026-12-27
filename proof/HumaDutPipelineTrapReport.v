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
Module PipelineTrapReport.
Import PipelineTrapSimple.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Definition page:=word old 89888=16 \/ word old 89888=32.
Definition value:=if (word old 89888=?16)||(word old 89888=?32)
 then PipelineTrapValue.payload old=PipelineDataEffective.address env s j
 else PipelineTrapSimple.value old st.
Definition report:=~ecall old /\ ~mdeleg old /\ PipelineTrapTarget.direct s j /\ EpcStep.even old /\
 ModeNextTrap.cause old=ModeNextCause.exception st /\ value /\ ~KnownMismatch.seip env s j i.
Lemma active:ModeNextCause.exception st=15 \/ ModeNextCause.exception st=13 ->
 LoadDecode.memory st=true.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (PipelineTrapAddress.fault _ _ H (proj2 (EdgeRetire.active_iff _ _ _ _ L) E)) as [U V].
 unfold ModeNextCause.exception.
 repeat match goal with |-context[if flag st ?k then _ else _] =>
  destruct (flag st k) eqn:?;try solve [intros [Z|Z];discriminate Z] end.
 all:intros _;first [apply U;assumption|apply V;assumption].
Qed.
Lemma tval:~ecall old -> ModeNextTrap.cause old=ModeNextCause.exception st ->
 (PipelineTrapSimple.value old st <-> value).
Proof.
 intros B C. unfold value. destruct ((_=?16)||(_=?32)) eqn:W;[|reflexivity].
 apply orb_true_iff in W. rewrite !Z.eqb_eq in W.
 assert (M:LoadDecode.memory st=true).
 { apply active. rewrite <-C. unfold ModeNextTrap.cause. destruct W as [K|K];rewrite K;
     [left|right];reflexivity. }
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as A.
 pose proof (ReadRoute.bit_value _ _ _ _ (proj1 (LoadDecode.decode_paths d st H A))) as R.
 rewrite <-(PipelineTrapSimple.value_iff _ _ B).
 rewrite (PipelineTrapAddress.page d old st H A (eq_trans (PipelineTrapSimple.cause old B) C) W).
 unfold st. now rewrite (PipelineDataEffective.memory _ _ _ _ L E N (eq_trans R M)).
Qed.
Lemma raised:report -> flag st 99521=true.
Proof.
 intros (_&_&_&_&C&_). destruct (Frame.at_edge _ _ _ _ L) as [d H].
 apply (proj2 (PipelineTrapFault.exact d st H)). left. rewrite <-C. exact (expected old).
Qed.
Theorem exact:CsrIrq.synchronous old=true -> ~PipelineIrqAdmits.missed old ->
 (PipelineTrapDecision.report env s j <-> report).
Proof.
 intros S0 IRQ. split.
 - intro D. assert (B:~ecall old) by (intro K;exact (PipelineEcallExclude.impossible _ _ _ _ L E N S0 K D)).
   destruct (proj1 (simplify _ _ _ B) D) as (_&M&T&P&C&V&F).
   exact (conj B (conj M (conj T (conj P (conj C (conj (proj1 (tval B C) V) F)))))).
 - intros (B&M&T&P&C&V&F). apply (proj2 (simplify _ _ _ B)).
   exact (conj IRQ (conj M (conj T (conj P (conj C (conj (proj2 (tval B C) V) F)))))).
Qed.
End Step.
End PipelineTrapReport.
