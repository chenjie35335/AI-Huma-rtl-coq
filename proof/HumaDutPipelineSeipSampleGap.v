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
Module PipelineSeipSampleGap.
Import Bus CsrPathAliasWindow CsrPathReadFamily.
Local Open Scope Z_scope.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let rd:=bitSlice x 7 12.
Let a:=bitSlice x 20 32.
Let f:=PipelineZicsrRegisters.field a.
Let r:=PipelineZicsrTiming.sample s (RobPhysical.index old i) j.
Let p:=Nat.pred j.
Let recovery:=flag (fst(s p)) 236994.
Definition exposed:=
 match f with
 | Changing CsrPathAliasRead.MIP=>True
 | Changing CsrPathAliasRead.SIP=>Z.testbit (word old 235491) 9=true
 | _=>False end.
Definition pulse:=
 if recovery then exists t,(r<=t<j)%nat /\ flag (env t) 6=true /\
   (forall z,(t<z<j)%nat -> flag (env z) 6=false) /\
   flag (env t) 5<>pending_bit s r 9
 else PipelineSeipTop.changed (env p) (fst(s p)).
Definition gap:=CsrPathRequest.candidate x=true /\ rd<>0 /\ exposed /\ pulse.
Definition pin b:=if recovery then restored env s r j b else PipelineZicsrPulse.quiet env s j b.
Definition others:=rd<>0 ->
 match f with
 | Changing CsrPathAliasRead.MIP=>pin 11 /\ pin 7
 | Changing CsrPathAliasRead.SIP=>True
 | _=>PipelineZicsrMasks.visible old a end.
Lemma no_pulse:~pulse <-> pin 9.
Proof.
 unfold pulse,pin. destruct recovery;[|exact (PipelineSeipTop.stable _ _)].
 change (~(exists t,(r<=t<j)%nat /\ ext (env t) 9=true /\
   (forall z,(t<z<j)%nat -> ext (env z) 9=false) /\
   data (env t) 9<>pending_bit s r 9) <-> restored env s r j 9).
 split.
 - intros D t B E P. destruct (Bool.bool_dec (data (env t) 9) (pending_bit s r 9)) as [V|V];[exact V|].
   exfalso. apply D. exists t. auto.
 - intros D (t&B&E&P&V). exact (V (D t B E P)).
Qed.
Lemma isolate:PipelineZicsrMasks.registers env s j <-> (rd<>0 -> exposed -> ~pulse) /\ others.
Proof.
 unfold PipelineZicsrMasks.registers,PipelineZicsrPulse.pins,PipelineZicsrTiming.restored_pins,
   exposed,others,pin. cbv zeta. fold old i x rd a f p r recovery.
 rewrite no_pulse. unfold pin.
 generalize (PipelineZicsrMasks.visible old a). intro V.
 destruct f as [k|[]| | ];cbn [PipelineZicsrBypass.pending machine_ok sip_ok];
   destruct recovery;try tauto.
 - unfold sip_ok. fold old. tauto.
 - unfold machine_ok. tauto.
Qed.
Definition remaining:=CsrPathRequest.candidate x=true ->
  (CsrPathRequest.write x=true -> PipelineZicsrMasks.writes env s j) /\ others.
Lemma split_fields:PipelineSeipRead.remaining env s j <-> ~gap /\ remaining.
Proof.
 unfold PipelineSeipRead.remaining,gap,remaining. fold old i x rd. rewrite isolate.
 generalize (CsrPathRequest.write x=true -> PipelineZicsrMasks.writes env s j) others exposed pulse. tauto.
Qed.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis O:PipelineZicsrRetire.operation env s j.
Hypothesis Y:PipelineZicsrPermit.normal env s j.
Lemma report:PipelineZicsrReturn.returned env s j <-> ~gap /\ others.
Proof.
 pose proof O as (E&T&K&_). pose proof (proj2 (PipelineZicsrPermit.arbitration _ _ _ _ L E N T K) Y) as A.
 rewrite (PipelineZicsrReadState.result _ _ _ _ L),(PipelineZicsrEndpoints.read _ _ _ _ L N O A),
    (PipelineZicsrMasks.endpoint _ _ _ _ L N O Y),isolate.
 unfold gap. fold i x in K. generalize others exposed pulse. tauto.
Qed.
Theorem data69:PhysicalEvent.passes st 69 <-> ~gap /\ others.
Proof.
 rewrite <-report. destruct O as (E&T&K&R).
 pose proof (proj2 (PipelineZicsrPermit.arbitration _ _ _ _ L E N T K) Y) as A.
 split.
 - intro X. exact (proj1 (PipelineZicsrReturn.needed _ _ _ _ L E N T A K (R Y))
   (PipelineGprReverse.needs _ _ _ _ L E X)).
 - intro D. exact (proj2 (PipelineZicsrReturn.registers _ _ _ _ L E N T A K (R Y)) D 69%nat ltac:(lia)).
Qed.
Lemma sample_match:rd<>0 -> (~pulse <-> pending_bit s r 9=pending_bit s j 9).
Proof.
 intro D. rewrite no_pulse. unfold pin.
 destruct (PipelineZicsrTiming.time _ _ _ _ L N O Y D) as [H [J R]].
 change (PipelineZicsrSample.cycle s (Prf.preg old i) j=r) in H.
 fold old i in J,R. rewrite H in J,R. pose proof (DutEdge.previous _ _ _ _ L) as K.
 destruct recovery eqn:B.
 - split.
   + intro T. symmetry. exact (CsrPathAliasWindow.stable init env s r j 9 K ltac:(lia) ltac:(lia) R T).
   + exact (PipelineZicsrPins.necessary init env s r j 9 K R ltac:(lia)).
 - destruct (PipelineZicsrPulse.time _ _ _ _ L N O Y D B) as [P [T F]].
   fold old i p in P. rewrite H in P. rewrite P.
   symmetry. exact (PipelineZicsrPulse.transient _ _ _ _ L T F 9 ltac:(lia)).
Qed.
Lemma sampled:rd<>0 -> exposed -> (~gap <-> pending_bit s r 9=pending_bit s j 9).
Proof.
 intros D E. rewrite <-(sample_match D). unfold gap.
 assert (X:CsrPathRequest.candidate x=true) by exact (proj1 (proj2 (proj2 O))). tauto.
Qed.
End Step.
Section Failure.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis O:PipelineZicsrRetire.operation env s j.
Theorem failed:gap env s j -> ~PhysicalChecker.checked (fst(s(S j))).
Proof.
 intros G C. destruct (proj1 (PipelineZicsrRetire.checker _ _ _ _ L N O) C) as (Y&_&R&_).
 exact (proj1 (proj1 (report _ _ _ _ L N O Y) R) G).
Qed.
End Failure.

End PipelineSeipSampleGap.
