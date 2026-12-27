From Huma Require Import HumaDutPipelineZicsrFetch.
From Huma Require Import HumaDutPipelineZicsrSide.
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
From Huma Require Import HumaDutPipelineZicsrTop HumaDutPipelineZicsrBanks
 HumaDutPipelineZicsrStale HumaDutPipelineZicsrPermit HumaDutCsrPathBundle.
From Huma Require Import HumaDutPipelineZicsrGrant HumaDutCsrNormalImmediate HumaDutCsrNormalReadResult.
From Huma Require Import HumaDutPipelineZicsrPending.
From Huma Require Import HumaDutCsrPathPermit HumaDutCsrPathAccess.
From Huma Require Import HumaDutPipelineZicsrEnable.
From Huma Require Import HumaDutPipelineZicsrEpc HumaDutPipelineZicsrDelegate HumaDutPipelineZicsrVector HumaDutCsrNormalPins.
From Huma Require Import HumaDutPipelineStatusDelta HumaDutPipelineStatusWrite.
From Huma Require Import HumaDutPipelineZicsrReturn.
From Huma Require Import HumaDutPipelineZicsrReadOnly.
From Huma Require Import HumaDutPipelineZicsrWideTrap HumaDutPipelineZicsrWideBank HumaDutPipelineWideMasks.
From Huma Require Import HumaDutPipelineZicsrRetire HumaDutPipelineZicsrReadState HumaDutPipelineZicsrBankPrior
 HumaDutPipelineZicsrReadPending HumaDutPipelineZicsrReadTrap HumaDutPipelineStaleMasks HumaDutCsrNormalPort HumaDutCsrNormalBitMatch.
From Huma Require Import HumaDutPipelineZicsrBefore HumaDutPipelineZicsrBypass HumaDutPipelineZicsrSample.
From Huma Require Import HumaDutPipelineZicsrBuffered HumaDutCsrNormalPort.
From Huma Require Import HumaDutPipelineZicsrEndpoints HumaDutPipelineZicsrPlain HumaDutPipelineZicsrRaw
 HumaDutCsrNormalReadDut HumaDutCsrPathMachine HumaDutCsrNormalData HumaDutCsrWrite HumaDutCsrPathReadFamily
 HumaDutPipelineZicsrRegisters HumaDutPipelineZicsrBypass HumaDutPipelineZicsrPermit HumaDutCsrPathPermit
 HumaDutCsrPathAccess HumaDutSeip HumaDutCsrNormalPort HumaDutTrapNextIrq.
From Huma Require Import HumaCsrChecker HumaDutPipelineZicsrNarrow HumaDutIrqDeleg HumaDutCsrPathMachineMask
 HumaDutCsrPathMachineHeld HumaDutCsrPathTrapHeld HumaDutCsrPathCommit HumaDutCsrPathAliasRead
 HumaDutCsrNormalPort HumaDutCsrPathSource HumaDutCsrPathZicsr HumaDutPipelineStoreMasks.
From Huma Require Import HumaDutPipelineZicsrPlainWrite HumaDutCsrPathSStatus HumaDutCsrNormalPins HumaDutBankPins HumaStoreChecker HumaDutStatusBits
 HumaDutPipelineZicsrVector HumaDutPipelineZicsrDelegate HumaDutPipelineZicsrSide.
From Huma Require Import HumaDutPipelineZicsrSpecialWrite.
From Huma Require Import HumaDutPipelineZicsrLowWrite HumaDutPipelineStatusData.
From Huma Require Import HumaDutPipelineZicsrDelegated HumaDutCsrPathReads HumaDutCsrPathWrite.
From Huma Require Import HumaDutPipelineZicsrStatusBits HumaDutPipelineZicsrExtWrite HumaDutStatusShadow.
From Huma Require Import HumaDutPipelineZicsrStatusWrite HumaDutPipelineZicsrStatusZero HumaDutPipelineStatusData.
From Huma Require Import HumaDutPipelineZicsrBlind HumaDutCsrNormalTrim.
From Huma Require Import HumaDutPipelineZicsrTail.
From Huma Require Import HumaDutPipelineZicsrWrites HumaDutPrf HumaDutArb HumaDutPrfBank
 HumaDutArbReplay HumaDutStqDataProducer HumaDutStqDataForward HumaDutPipelineZicsrResult
 HumaDutPipelineZicsrValue HumaDutPipelineZicsrPins HumaDutCsrPathAliasWindow HumaDutCsrPathReadBanks HumaDutCsrPathHeld.
From Huma Require Import HumaDutPipelineZicsrReads HumaDutCsrPathPendingHold HumaDutCsrPathGroupDone
 HumaDutCsrPathCompletion HumaDutWbRobNonzero HumaDutGprLast HumaDutPipelineSeipOwner HumaDutCsrPathGprRoute.
From Huma Require Import HumaDutPipelineZicsrPulse HumaDutPipelineLastHit HumaDutPipelineLsu HumaDutGprLastPath
 HumaDutCsrPathClassHistory HumaDutWbRobTransition HumaDutWbRobExclusive HumaDutRobDonePhysical HumaDutArbResults
 HumaDutArbIssue HumaDutArbExec HumaDutRobDoneIndex.
From Huma Require Import HumaDutPipelineZicsrTiming.
From Huma Require Import HumaDutPipelineZicsrMasks HumaDutTrapNextWrite HumaDutStatusRoute.
From Huma Require Import HumaDutPipelineZicsrIdle HumaDutCsrNormalIssue HumaDutCsrNormalHistory
 HumaDutCsrNormalBuffer HumaDutCsrNormalSlotHistory HumaDutPipelineSeipSurvivor
 HumaDutPipelineSeipPrior HumaDutPipelineSeipInterrupted HumaDutPipelineSeipOff
 HumaDutPipelineZicsrStale HumaDutCsrPathLink HumaDutPipelineSeipAddress HumaDutCsrPathProgress HumaDutTrapPriority.
From Huma Require Import HumaDutPipelineSeipTerminal HumaDutPipelineSeipTop HumaDutPipelineSeipLeak
 HumaDutPipelineZicsrHistory HumaDutCsrPathCommand HumaDutPipelineEventBefore.
Module PipelineSeipRead.
Import Bus PhysicalEvent.
Local Open Scope Z_scope.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Definition gap:=CsrPathRequest.candidate x=true /\ CsrPathRequest.write x=false /\ PipelineSeipTop.changed (env j) old.
Definition remaining:=CsrPathRequest.candidate x=true ->
  (CsrPathRequest.write x=true -> PipelineZicsrMasks.writes env s j) /\ PipelineZicsrMasks.registers env s j.
Definition retained:=CsrPathRequest.candidate x=true /\ CsrPathRequest.write x=false /\
  PipelineZicsrIdle.changes (env j) old<>0.
Lemma split_fields:
 (CsrPathRequest.candidate x=true ->
  (if CsrPathRequest.write x then PipelineZicsrMasks.writes env s j else Seip.stable (env j) old) /\
    PipelineZicsrMasks.registers env s j) <-> ~gap /\ remaining.
Proof.
 unfold gap,remaining. generalize (PipelineZicsrMasks.writes env s j) (PipelineZicsrMasks.registers env s j).
 intros P Q. destruct (CsrPathRequest.candidate x), (CsrPathRequest.write x);try rewrite <-PipelineSeipTop.stable;intuition discriminate.
Qed.
Lemma split_bank:
 (if CsrPathRequest.candidate x then PipelineZicsrIdle.result env s j else PipelineEventBefore.terminal (env j) old i) <->
 ~(PipelineSeipTerminal.ordinary env s j \/ retained \/ gap) /\ remaining.
Proof.
 unfold retained,gap,remaining,PipelineZicsrIdle.result,PipelineZicsrIdle.idle,PipelineZicsrIdle.external,
   PipelineSeipTerminal.ordinary. fold old i x.
 generalize (PipelineZicsrMasks.writes env s j) (PipelineZicsrMasks.registers env s j).
 intros P Q.
 destruct (CsrPathRequest.candidate x);[|rewrite PipelineSeipTerminal.terminal;intuition discriminate].
 destruct (CsrPathRequest.write x);[intuition discriminate|].
 rewrite <-PipelineSeipTop.stable. destruct (Z.eq_dec (PipelineZicsrIdle.changes (env j) old) 0);intuition discriminate.
Qed.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis O:PipelineZicsrRetire.operation env s j.
Hypothesis W:CsrPathRequest.write x=false.
Lemma stable:Seip.stable (env j) old <-> ~gap.
Proof.
 rewrite <-PipelineSeipTop.stable. unfold gap.
 assert (B:CsrPathRequest.candidate x=true) by exact (proj1 (proj2 (proj2 O))). tauto.
Qed.
Theorem checker:PhysicalChecker.checked st <->
 PipelineZicsrPermit.normal env s j /\ ~(retained \/ gap) /\ PipelineZicsrReturn.returned env s j /\ PipelineZicsrFetch.matches old i.
Proof.
 unfold st. rewrite (PipelineZicsrHistory.checker _ _ _ _ L N O W). fold old i.
 rewrite stable. unfold retained. assert (B:CsrPathRequest.candidate x=true) by exact (proj1 (proj2 (proj2 O))).
 generalize (PipelineZicsrPermit.normal env s j) (PipelineZicsrReturn.returned env s j) (PipelineZicsrFetch.matches old i).
 intros P Q R. destruct (Z.eq_dec (PipelineZicsrIdle.changes (env j) old) 0);tauto.
Qed.
Hypothesis Y:PipelineZicsrPermit.normal env s j.
Lemma pair:
 (passes st 37 <-> ~gap /\ ~PipelineSeipLeak.leak env s j) /\
 (passes st 51 <-> ~gap /\ ~PipelineSeipLeak.leak env s j).
Proof.
 rewrite <-stable.
 destruct O as (E&T&K&Rest).
 pose proof (PipelineZicsrStale.masks _ _ _ _ L E N T K (Rest Y) W) as D.
 assert (H:Z.testbit (word old 235487) 9=CsrPathCommand.previous env s j).
 { pose proof (CsrPathCommit.positive _ _ _ _ L E) as B. unfold old.
   destruct j;[contradiction|exact (CsrPathCommand.history _ _ _ _ (DutEdge.previous _ _ _ _ L))]. }
 unfold Seip.stable. rewrite H. exact D.
Qed.
Theorem failed:gap -> ~passes st 37 /\ ~passes st 51 /\ ~PhysicalChecker.checked st.
Proof.
 intro G. destruct pair as [M S0]. split;[intro X;exact (proj1 (proj1 M X) G)|].
 split;[intro X;exact (proj1 (proj1 S0 X) G)|].
 intro C. exact (proj1 (proj2 (proj1 checker C)) (or_intror G)).
Qed.
End Step.

End PipelineSeipRead.
