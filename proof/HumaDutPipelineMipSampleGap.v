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
Module PipelineMipSampleGap.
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

Definition changed b:=
 if recovery then exists t,(r<=t<j)%nat /\ ext (env t) b=true /\
   (forall z,(t<z<j)%nat -> ext (env z) b=false) /\
   data (env t) b<>pending_bit s r b
 else ext (env p) b=true /\ data (env p) b<>pending_bit s p b.
Lemma mip:f=Changing CsrPathAliasRead.MIP <-> a=0x344.
Proof.
 unfold f,PipelineZicsrRegisters.field. split;[|intros ->;reflexivity].
 destruct (find (fun g=>CsrPathReadFamily.address g=?a) PipelineZicsrRegisters.columns) as [g|] eqn:F;[|discriminate].
 intros ->. symmetry. exact (proj1 (Z.eqb_eq _ _) (proj2 (find_some _ _ F))).
Qed.
Definition gap:=CsrPathRequest.candidate x=true /\ rd<>0 /\ a=0x344 /\ (changed 11 \/ changed 7).
Definition others:=rd<>0 -> if PipelineZicsrBypass.pending f then True else PipelineZicsrMasks.visible old a.
Lemma stable b:~changed b <-> PipelineSeipSampleGap.pin env s j b.
Proof.
 unfold changed,PipelineSeipSampleGap.pin. fold p recovery old i r.
 destruct recovery.
 - split.
   + intros D t B E P. destruct (Bool.bool_dec (data (env t) b) (pending_bit s r b)) as [V|V];[exact V|].
     exfalso. apply D. exists t. auto.
   + intros D (t&B&E&P&V). exact (V (D t B E P)).
 - unfold PipelineZicsrPulse.quiet. fold p.
   destruct (Bool.bool_dec (data (env p) b) (pending_bit s p b));tauto.
Qed.
Lemma isolate:CsrPathRequest.candidate x=true -> (PipelineSeipSampleGap.others env s j <-> ~gap /\ others).
Proof.
 intro K. unfold PipelineSeipSampleGap.others,gap,others. fold old i x rd a f. rewrite K,<-mip.
 generalize (PipelineZicsrMasks.visible old a). intro V.
 destruct f as [k|[]| | ];cbn [PipelineZicsrBypass.pending];try rewrite <-!stable;intuition discriminate.
Qed.
Definition remaining:=CsrPathRequest.candidate x=true ->
  (CsrPathRequest.write x=true -> PipelineZicsrMasks.writes env s j) /\ others.

Lemma split_fields:PipelineSeipSampleGap.remaining env s j <-> ~gap /\ remaining.
Proof.
 unfold PipelineSeipSampleGap.remaining,remaining. fold i x. split.
 - intro D. split.
   + intro G. exact (proj1 (proj1 (isolate (proj1 G)) (proj2 (D (proj1 G)))) G).
   + intro K. exact (conj (proj1 (D K)) (proj2 (proj1 (isolate K) (proj2 (D K))))).
 - intros [G D] K. exact (conj (proj1 (D K)) (proj2 (isolate K) (conj G (proj2 (D K))))).
Qed.
Lemma split_bank:
 (if CsrPathRequest.candidate x then PipelineZicsrIdle.result env s j else PipelineEventBefore.terminal (env j) old i) <->
 ~(gap \/ PipelineSeipSampleGap.gap env s j \/ PipelineSeipTerminal.ordinary env s j \/ PipelineSeipRead.retained env s j \/ PipelineSeipRead.gap env s j) /\ remaining.
Proof.
 unfold x,i,old. rewrite (PipelineSeipRead.split_bank env s j),PipelineSeipSampleGap.split_fields,split_fields. tauto.
Qed.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis O:PipelineZicsrRetire.operation env s j.
Hypothesis Y:PipelineZicsrPermit.normal env s j.

Lemma report:PipelineZicsrReturn.returned env s j <-> ~PipelineSeipSampleGap.gap env s j /\ ~gap /\ others.
Proof.
 rewrite (PipelineSeipSampleGap.report _ _ _ _ L N O Y),isolate;[tauto|exact (proj1 (proj2 (proj2 O)))].
Qed.
Theorem data69:PhysicalEvent.passes st 69 <-> ~PipelineSeipSampleGap.gap env s j /\ ~gap /\ others.
Proof.
 unfold st. rewrite (PipelineSeipSampleGap.data69 _ _ _ _ L N O Y),isolate;[tauto|exact (proj1 (proj2 (proj2 O)))].
Qed.
Lemma sample_match b (I:0<=b<32):rd<>0 -> (~changed b <-> pending_bit s r b=pending_bit s j b).
Proof.
 intro D. rewrite stable. unfold PipelineSeipSampleGap.pin. fold p recovery old i r.
 destruct (PipelineZicsrTiming.time _ _ _ _ L N O Y D) as [H [J R]].
 change (PipelineZicsrSample.cycle s (Prf.preg old i) j=r) in H.
 fold old i in J,R. rewrite H in J,R. pose proof (DutEdge.previous _ _ _ _ L) as K.
 destruct recovery eqn:B.
 - split.
   + intro T. symmetry. exact (CsrPathAliasWindow.stable init env s r j b K ltac:(lia) ltac:(lia) R T).
   + exact (PipelineZicsrPins.necessary init env s r j b K R ltac:(lia)).
 - destruct (PipelineZicsrPulse.time _ _ _ _ L N O Y D B) as [P [T F]].
   fold old i p in P. rewrite H in P. rewrite P.
   symmetry. exact (PipelineZicsrPulse.transient _ _ _ _ L T F b ltac:(lia)).
Qed.

Lemma sampled:rd<>0 -> a=0x344 ->
 (~gap <-> pending_bit s r 11=pending_bit s j 11 /\ pending_bit s r 7=pending_bit s j 7).
Proof.
 intros D E. rewrite <-(sample_match 11 ltac:(lia) D),<-(sample_match 7 ltac:(lia) D).
 unfold gap. assert (X:CsrPathRequest.candidate x=true) by exact (proj1 (proj2 (proj2 O))). tauto.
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
 exact (proj1 (proj2 (proj1 (report _ _ _ _ L N O Y) R)) G).
Qed.
End Failure.

End PipelineMipSampleGap.
