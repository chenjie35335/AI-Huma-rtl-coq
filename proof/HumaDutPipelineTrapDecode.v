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
From Huma Require Import HumaDutPipelineFenceBank HumaDutPipelineWalk HumaDutFenceNextFetch
 HumaDutWalkNextMode HumaDutFrontRetired HumaDutFrontTranslation HumaDutRefinement
 HumaDutWalkTrace HumaDutFetchValid HumaDutPipelineStable.
From Huma Require Import HumaDutLdStep.
From Huma Require Import HumaDutPipelineFenceDecode.
From Huma Require Import HumaDutPipelineZicsrPorts HumaDutPipelineZicsrAddress
 HumaDutPipelineZicsrNext HumaDutPipelineZicsrRead HumaDutPipelineFenceTop
 HumaDutCsrPathField HumaDutCsrPathRequest HumaDutPipelineSeipKnownBus
 HumaDutPipelineSeipSurvivor HumaDutPipelineTrapEvent HumaDutPipelineTrapFault
 HumaDutPipelineIrqAdmits HumaDutIrqExact HumaDutModeNextCause HumaDutFenceNextDenied.
From Huma Require Import HumaDutPipelineZicsrRegisters.
From Huma Require Import HumaDutPipelineZicsrGate HumaDutPipelineZicsrLegal
 HumaDutPipelineCsrEcall HumaDutCsrPathPermit HumaDutCsrPathAccess HumaDutCsrPathDenied
 HumaDutPipelineFetchReport HumaDutModeTrace HumaDutFaultFetch HumaDutFaultVector
 HumaDutFenceFaultMemory HumaDutFenceFaultBranch HumaDutPipelineZicsrTop.
From Huma Require Import HumaDutTrapLogic.
From Huma Require Import HumaDutPipelineTrapFence HumaDutFenceNextFetch
 HumaDutFenceNextDenied HumaDutPipelineZicsrPermit HumaDutPipelineFenceDecode.
From Huma Require Import HumaDutCsrNormalStep HumaDutModeNextFault HumaDutFaultLegal.
From Huma Require Import HumaDutPipelineOperandDecode HumaDutRdDecode HumaDutPtwNextQuery
 HumaDutPipelineBranch HumaDutPipelineRegular HumaDutGprPositiveLookup HumaDutNpcDeepRaw
 HumaDutNpcDeepRob HumaDutNpcDeepVector HumaDutPipelineSystemGates HumaDutPipelineFenceDomain
 HumaDutCsrPathRequest HumaDutPipelineZicsrPermit HumaDutCsrPathDenied HumaDutFenceNextFetch.
From Huma Require Import HumaDutPipelineDomain HumaDutPipelineFetchReport HumaDutFaultFetch HumaDutModeNextRef.
From Huma Require Import HumaDutPipelineTrapOrigin.
Module PipelineTrapDecode.
Import PipelineTrapOrigin.
Section Circuit.
Variable st:State.
Lemma three:ModeNextCause.exception st=3 <-> flag st 224209=true.
Proof.
 unfold ModeNextCause.exception. destruct (flag st 224209);[split;reflexivity|].
 repeat match goal with |-context[if flag _ ?k then _ else _] =>
   destruct (flag st k);try solve [split;discriminate] end.
Qed.
Lemma twelve:ModeNextCause.exception st=12 <-> flag st 224209=false /\ flag st 224154=true.
Proof.
 unfold ModeNextCause.exception. destruct (flag st 224209);[intuition discriminate|].
 destruct (flag st 224154);[intuition|].
 repeat match goal with |-context[if flag _ ?k then _ else _] =>
   destruct (flag st k);try solve [intuition discriminate] end.
Qed.
Lemma two:ModeNextCause.exception st=2 <-> flag st 224209=false /\ flag st 224154=false /\
 flag st 224101=false /\ flag st 224069=true.
Proof.
 unfold ModeNextCause.exception.
 repeat match goal with |-context[if flag _ ?k then _ else _] =>
   destruct (flag st k);try solve [intuition discriminate] end.
Qed.
End Circuit.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let ok:=PipelineFetchReport.accepts old i.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis IRQ:word st 208728=0.
Let Act:=proj2 (EdgeRetire.active_iff _ _ _ _ L) E.
Lemma pins:flag st 224154=negb ok /\ LoadDecode.accepted st=ok /\
 flag st 224209=ok && (1048691=?x).
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (PipelineFetchReport.selected _ _ _ _ L) as Y. fold old st i ok in Y.
 rewrite (page d st H Act IRQ),(brk d st H Act),(accept d st H Act IRQ),Y.
 split;[reflexivity|]. split;[reflexivity|].
 destruct ok eqn:F;[|reflexivity].
 pose proof (PipelineZicsrPermit.instruction _ _ _ _ L E N
   (eq_trans (accept d st H Act IRQ) Y)) as X. fold st i x in X. now rewrite X.
Qed.
Theorem instruction:ModeNextCause.exception st=12 <-> ok=false.
Proof.
 destruct pins as [P [_ B]]. rewrite twelve,P,B. destruct ok;intuition discriminate.
Qed.
Theorem breakpoint:ModeNextCause.exception st=3 <-> ok=true /\ x=1048691.
Proof.
 rewrite three,(proj2 (proj2 pins)),andb_true_iff,Z.eqb_eq. intuition congruence.
Qed.
Theorem invalid:ModeNextCause.exception st=2 <->
 ok=true /\ x<>1048691 /\ (~decoded x \/ flag st 224016=true).
Proof.
 destruct pins as [P [Ac B]]. rewrite two,P,B.
 destruct ok eqn:V;[|intuition discriminate].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (PipelineZicsrPermit.instruction _ _ _ _ L E N Ac) as X. fold st i x in X.
 pose proof (proj2 (proj2 (FaultFetch.clear d st H Act IRQ (PipelineTrapFence.fetch _ _ H Ac)))) as No.
 assert (R:flag st 224101=false) by (unfold flag;rewrite No;reflexivity).
 rewrite R,(illegal d st H Act Ac),X,andb_true_l,Z.eqb_neq. intuition congruence.
Qed.
End Trace.
End PipelineTrapDecode.
