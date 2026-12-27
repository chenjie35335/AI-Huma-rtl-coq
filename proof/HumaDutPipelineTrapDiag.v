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
From Huma Require Import HumaDutPipelineTrapBackReduced HumaDutPipelineTrapDiagPorts
 HumaDutPipelineTrapDiagHistory HumaDutPipelineTrapStepPulse HumaDutNpcNextRead
 HumaDutNpcNextCapture HumaDutRobDonePhysical HumaDutNpc HumaDutStqWrite.
Module PipelineTrapDiag.
Import PipelineTrapDiagPorts.
Lemma canonical x:x=PipelineTrapValue.illegal x <->
 bitSlice x 0 2=3 \/ 0<=x<2^16.
Proof.
 unfold PipelineTrapValue.illegal. destruct (Z.eqb_spec (bitSlice x 0 2) 3) as [H|H];[tauto|].
 change (bitSlice x 0 16) with (StqWrite.cut x 0 16). rewrite StqWrite.cut_zero by lia.
 split;[intro X;pose proof (Z.mod_pos_bound x (2^16) ltac:(lia));lia|].
 intros [Y|Y];[contradiction|symmetry;exact (Z.mod_small _ _ Y)].
Qed.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let tag:=word old 89888.
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let n:=RobPhysical.index old i.
Definition written:=PipelineTrapDiagHistory.last s j n.
Definition delegated:=ModeNextRef.delegated (TrapLogic.mode old) (word old 235492) 2.
Definition illegal:=
 match written with
 | Some y=>y=(if delegated then PipelineTrapValue.illegal x else 0)
 | None=>if delegated then bitSlice x 0 2=3 \/ 0<=x<2^16 else x=0
 end.
Definition tval:=
 if (tag=?2)||(tag=?64) then True
 else if (tag=?16)||(tag=?32) then get_or written x=PipelineDataEffective.address env s j
 else if tag=?128 then illegal else FtqPcRead.pc old=0.
Definition report:=PipelineTrapRouting.valid s j /\ PipelineTrapRouting.vector s j mod 4=0 /\
 (tag<>2048 -> EpcStep.even old) /\ PipelineTrapReduced.cause env s j /\ tval /\ Seip.stable (env j) old.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis I:CsrIrq.taken old=false.
Hypothesis Y:CsrIrq.synchronous old=true.
Hypothesis G:DutTrace.guarded old (nth 113 assert_ports (0,0)).
Lemma payload:PipelineTrapValue.payload old=get_or written x.
Proof.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 destruct (RobPhysical.event _ _ _ _ _ L E) as [I0 [V [_ A]]].
 pose proof (PipelineTrapStepPulse.first _ _ _ _ L E Y) as First.
 assert (X:PipelineTrapValue.payload old=Npc.target old i) by (unfold i;rewrite First;reflexivity).
 rewrite X,(NpcNextRead.target d old i H V I0).
 pose proof (proj1 (A i ltac:(lia))) as J.
 unfold written,x,GprOrigin.source,old,n,i in *.
 pose proof (CsrPathCommit.positive _ _ _ _ L E).
 destruct j as [|k];[lia|exact (PipelineTrapDiagHistory.reconstructed _ _ _ _ _ P J)].
Qed.
Lemma value_exact:PipelineTrapBefore.value env s j <-> tval.
Proof.
 unfold PipelineTrapBefore.value,tval. fold old i x tag delegated. rewrite payload.
 destruct ((_=?_)||(_=?_));[reflexivity|]. destruct ((_=?_)||(_=?_));[reflexivity|].
 destruct (tag=?128);[|reflexivity]. unfold illegal.
 destruct written;[reflexivity|]. destruct delegated;[apply canonical|reflexivity].
Qed.
Lemma equivalent:PipelineTrapReduced.report env s j <-> report.
Proof. unfold PipelineTrapReduced.report,report. rewrite value_exact. reflexivity. Qed.
Theorem exact:PipelineTrapBefore.report env s j <-> report.
Proof. exact (iff_trans (PipelineTrapReduced.exact _ _ _ _ L E I Y G) equivalent). Qed.
End Step.
End PipelineTrapDiag.
