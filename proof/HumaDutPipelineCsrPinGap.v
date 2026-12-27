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
From Huma Require Import HumaDutPipelineSeipRead HumaDutPipelineGprReverse HumaDutCsrPathAliasWindow.
From Huma Require Import HumaDutPipelineSeipSampleGap.
From Huma Require Import HumaDutPipelineMipSampleGap.
From Huma Require Import HumaDutCsrNormalMisa HumaDutTrapNextVector.
From Huma Require Import HumaDutPipelineCsrReadGap.
From Huma Require Import HumaDutPipelineStatusWarl.
From Huma Require Import HumaDutPipelineCsrWriteGap.
Module PipelineCsrPinGap.
Import Bus CsrPathAliasWindow CsrPathReadFamily.
Local Open Scope Z_scope.
Import PipelineZicsrMasks CsrNormalBitMatch PipelineZicsrExtWrite.
(* The only observable differences left are in MIP bits 1, 5, 9.
   Injection overrides the DUT software value of bit 9. *)
Definition at_bit (a b:bool) v:=if Bool.eqb a b then 0 else v.
Lemma at_zero a b v:v<>0 -> (at_bit a b v=0 <-> a=b).
Proof. unfold at_bit. destruct a,b;cbn;intuition congruence. Qed.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).

Let a:=bitSlice x 20 32.

Let q:=word old 235487.
Let c:=CsrNormalImmediate.command x.
Let u:=if 4<=?LoadHistory.funct3 x then CsrNormalImmediate.zimm x else CsrNormalPort.operand old.
Let pins:=env j.
Let ext:=flag pins 6.
Let data:=flag pins 5.
Let wide:=PipelineZicsrBefore.wide old x.
Let delegated:=Z.testbit (word old 235491) 1.
Let dut:=drive c u q.
Let model:=drive c u (if wide then 0 else q).
Definition lost b:=at_bit (Z.testbit dut b) (Z.testbit model b) (2^b).
Definition seip:=if ext then at_bit data (Z.testbit q 9) 512 else 0.
Definition mip:=Z.lor (lost 1) (Z.lor (lost 5)
 (if ext then at_bit data (Z.testbit model 9) 512 else lost 9)).
Definition sip:=Z.lor seip (if delegated then lost 1 else 0).
Definition delta:=if a=?0x344 then mip else if a=?0x144 then sip else seip.
Lemma lost_zero b:0<=b<32 -> (lost b=0 <-> (wide=true -> soft c u q b)).
Proof.
 intro B. unfold lost,dut,model. rewrite at_zero by (apply Z.pow_nonzero;lia).
 destruct wide;[rewrite PipelineZicsrExtWrite.visible by exact B;tauto|intuition discriminate].
Qed.
Lemma seip_zero:seip=0 <-> Seip.stable pins old.
Proof.
 unfold Seip.stable,seip. fold ext data q. destruct ext;[rewrite at_zero by discriminate;tauto|intuition discriminate].
Qed.
Lemma mip_zero:mip=0 <->
 (if wide then soft c u q 1 /\ soft c u q 5 /\
   (if ext then data=written c u false else soft c u q 9)
 else ext=true -> data=written c u (Z.testbit q 9)).
Proof.
 unfold mip. rewrite !Z.lor_eq_0_iff,!lost_zero by lia.
 destruct ext;[rewrite at_zero by discriminate;unfold model;rewrite drive9|rewrite lost_zero by lia].
 all: generalize wide; intros [];change (Z.testbit 0 9) with false;intuition discriminate.
Qed.
Lemma sip_zero:sip=0 <-> Seip.stable pins old /\ (wide=true -> delegated=true -> soft c u q 1).
Proof.
 unfold sip. rewrite Z.lor_eq_0_iff,seip_zero. destruct delegated;[rewrite lost_zero by lia;tauto|intuition discriminate].
Qed.
Lemma isolate:PipelineCsrWriteGap.rest env s j <-> delta=0.
Proof.
 unfold PipelineCsrWriteGap.rest,reduced,delta. fold old i x a c u q pins wide delegated ext data.
 destruct (a=?0x344);cbn [orb];[symmetry;apply mip_zero|].
 destruct (a=?0x144);symmetry;[apply sip_zero|apply seip_zero].
Qed.
Definition gap:=CsrPathRequest.candidate x=true /\ CsrPathRequest.write x=true /\ delta<>0.
Lemma split_fields:PipelineCsrWriteGap.remaining env s j <-> ~gap.
Proof.
 unfold PipelineCsrWriteGap.remaining,gap. fold i x. rewrite isolate.
 destruct (Z.eq_dec delta 0);tauto.
Qed.
Lemma split_bank:
 (if CsrPathRequest.candidate x then PipelineZicsrIdle.result env s j else PipelineEventBefore.terminal (env j) old i) <->
 ~(gap \/ PipelineCsrWriteGap.gap env s j \/ PipelineCsrReadGap.gap env s j \/ PipelineMipSampleGap.gap env s j \/ PipelineSeipSampleGap.gap env s j \/ PipelineSeipTerminal.ordinary env s j \/ PipelineSeipRead.retained env s j \/ PipelineSeipRead.gap env s j).
Proof.
 unfold x,i,old. rewrite (PipelineCsrWriteGap.split_bank env s j),split_fields. tauto.
Qed.

Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis O:PipelineZicsrRetire.operation env s j.
Theorem failed:gap -> ~PhysicalChecker.checked st.
Proof.
 intros (_&W&D) C. destruct (proj1 (PipelineZicsrRetire.checker _ _ _ _ L N O) C) as (Y&I&R&_).
 pose proof (proj1 (PipelineZicsrBefore.report _ _ _ _ L) (conj I R)) as P.
 apply (proj1 (PipelineZicsrEndpoints.exact _ _ _ _ L N O Y)) in P.
 apply (proj1 (PipelineZicsrMasks.exact _ _ _ _ L N O Y)) in P.
 unfold PipelineZicsrMasks.result in P. fold i x in P. rewrite W in P. exact (D (proj1 isolate (proj2 (proj1 (PipelineCsrWriteGap.isolate _ _ _) (proj1 P))))).
Qed.
End Step.

End PipelineCsrPinGap.
