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
From Huma Require Import HumaDutPipelineTrapBackDecoder HumaDutPipelineTrapBackRaw HumaDutPipelineTrapRouting
 HumaDutRobDone HumaDutTrapPriority HumaDutNoWrite HumaDutFaultLegal HumaDutPipelineOperandDecode
 HumaDutCsrPathCommit HumaDutRobFlags.
From Huma Require Import HumaDutPipelineTrapBackReduced HumaDutPipelineTrapDecoder
 HumaDutPipelineFtqFault HumaDutMatchDiagJoint HumaDutMatchDiagField HumaDutMatchDiagTrace
 HumaDutMatchDiagVa HumaDutWalkNextBareFtq HumaDutFetchValid HumaDutMatchDiag HumaDutStqWrite
 HumaDutStqFastTypePf HumaDutStqFastTypeQNoAVector HumaDutStqFastTypeLink
 HumaDutPipelineRob HumaDutRobDonePhysical HumaDutDest.
From Huma Require Import HumaDutPipelineTrapStepNop HumaDutMatchFtqRead HumaDutMatchFront
 HumaDutGprOriginLink HumaDutFrontPacket HumaDutStq HumaDutWalkNextIqOrigin HumaDutWbRobRetained
 HumaDutIqWordTrace HumaDutWalkNextBareGroup HumaDutMatchSource HumaDutStqProtocol.
Module PipelineTrapStepFault.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let tag:=word old 89888.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Let P:=DutEdge.previous _ _ _ _ L.
Let B:=(proj1 (Slots.on_trace _ _ _ _ L)).
Lemma nop:FetchValid.fault old i=true -> x<>0 -> x=19.
Proof.
 intros F NZ.
 pose proof (FrontRetired.active _ _ _ _ L E (FrontRetired.history _ _ _ _ P N)) as R.
 pose proof (proj1 (FrontRetired.exact_word _ _ _ _ i P R)) as D.
 assert (A:x=Sequential.fetch env s j i).
 { pose proof (CsrPathCommit.positive _ _ _ _ L E) as J.
   unfold x in *. destruct j as [|k];[contradiction|].
   fold i in D. rewrite (GprOriginLink.same_packet _ _ _ _ i P B) in D;[exact D|].
   intro U. apply NZ. rewrite U. reflexivity. }
 destruct (Stq.on_trace _ _ _ _ P) as [d [H U]].
 destruct (MatchFtqRead.read _ _ i H U B) as [Q [M _]].
 destruct (FrontPacket.origin _ _ _ _ _ P (FrontPacket.known _ _ _ _ _ P Q
   (FrontRetired.initialized _ _ _ _ _ P R))) as (h&k&t&p&T&K&_&_&_&Sent&O&_).
 pose proof (WalkFtq.history _ _ _ _ L MatchDiagField.Fault) as V.
 
 rewrite (proj1 (proj2 (proj2 (WalkFtq.taps old i B)))) in F. apply Z.eqb_eq in F.
 change (pick old 1 (MatchDiag.field i 394)=MatchDiagTrace.view (MatchDiagJoint.selected s j i) MatchDiagField.Fault) in V.
 rewrite V in F. unfold MatchDiagJoint.selected in F.
 rewrite (MatchSource.recorded _ _ _ _ _ P) in F.
 rewrite A. unfold Sequential.fetch,MatchSource.group,MatchSource.provenance_at.
 unfold MatchFront.cycle in Sent |- *. rewrite Sent in F |- *. cbn [MatchFront.decode] in F |- *.
 pose proof (WbRobRetained.prefix _ _ _ _ k P ltac:(lia)) as Lk.
 rewrite (IqWordTrace.read _ _ _ _ _ _ Lk O M).
 change (MatchDiagTrace.view (word (WalkIqOrigin.cycle s k) 177195) MatchDiagField.Fault=1) in F.
 rewrite (proj2 (WalkIqOrigin.decode _ _ _ _ _ Lk O) MatchDiagField.Fault) in F.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ t P ltac:(lia))) as [d0 H0].
 exact (PipelineTrapStepNop.gate _ _ _ H0 M F).
Qed.
Lemma page : PipelineTrapReduced.cause env s j -> tag=16 \/ tag=32 -> FetchValid.fault old i=false.
Proof.
 intros C W. destruct (FetchValid.fault old i) eqn:F;[|reflexivity].
 unfold PipelineTrapReduced.cause in C. fold old i x tag in C.
 destruct W as [W|W];rewrite W in C;cbn [Z.eqb Pos.eqb] in C;
 destruct C as [_ [Q _]];assert (Z:x<>0) by (intro X;rewrite X in Q;discriminate);
 rewrite (nop F Z) in Q;discriminate.
Qed.
End Step.
End PipelineTrapStepFault.
