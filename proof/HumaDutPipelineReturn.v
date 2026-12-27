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
From Huma Require Import HumaDutPipelineSfencePermit HumaDutPipelineSfenceBank
 HumaDutPipelineSfenceNext HumaDutPipelineZicsrWalk HumaDutPipelineWalkContract
 HumaDutPipelineStable HumaDutWalkNextMode HumaDutPipelineTrapEvent HumaDutRobFlags.
From Huma Require Import HumaDutPipelineSystem HumaDutPipelineSfenceDecode.
From Huma Require Import HumaDutPipelineSystemDecode HumaDutPipelineSystemGates HumaDutPipelineWfi HumaDutCsrPathExact.
From Huma Require Import HumaDutPipelineReturnBank HumaDutPipelineReturnBits HumaDutPipelineReturnNext.
From Huma Require Import HumaDutPipelineReturnPermit.
Module PipelineReturn.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Definition operation:=Priority.event (env j) (env(S j)) old i /\ LdEnable.trap old=false /\
 (x=0x30200073 \/ x=0x10200073).
Definition agreement:=PipelineReturnPermit.normal env s j /\
 WalkMode.records old st i /\ PipelineReturnNext.aligned old x /\
 PipelineReturnBits.agrees (x=?0x30200073) (word old 235490) /\ Seip.stable (env j) old.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Theorem checker:operation -> (PhysicalChecker.checked st <-> agreement).
Proof.
 intros (E&T&K).
 assert (S0:PipelineSystemGates.special x) by (unfold PipelineSystemGates.special;tauto).
 destruct (PipelineSystemDecode.kind _ _ _ _ L E T S0) as [R Off].
 change (RobFlags.kind old i=PipelineSystemGates.classify x) in R.
 assert (Ty:RobFlags.kind old i=(if x=?0x30200073 then 14 else 15)).
 { rewrite R. destruct K as [U|U];rewrite U;reflexivity. }
 assert (Key:LoadHistory.key x=115) by (destruct K as [U|U];rewrite U;reflexivity).
 assert (Bad:FenceFetch.sf_key x<>0x12000073) by (destruct K as [U|U];rewrite U;discriminate).
 unfold agreement. rewrite <-(PipelineReturnPermit.arbitration _ _ _ _ L E N T K).
 exact (PipelineSystem.assemble _ _ _ _ L N E T Key Off
   (PipelineReturnNext.aligned old x)
   (PipelineReturnBits.agrees (x=?0x30200073) (word old 235490) /\ Seip.stable (env j) old)
   (fun _=>PipelineSystem.plain _ _ _ _ L N E Key Bad)
   (fun A=>PipelineReturnNext.next _ _ _ _ L E N T A K Ty)
   (fun A=>PipelineReturnBank.all _ _ _ _ L E N T A K Ty)).
Qed.
End Step.
End PipelineReturn.
