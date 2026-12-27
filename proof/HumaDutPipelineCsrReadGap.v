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
Module PipelineCsrReadGap.
Import Bus CsrPathAliasWindow CsrPathReadFamily.
Local Open Scope Z_scope.
Definition delta old a:=if PipelineZicsrMasks.wide old then PipelineZicsrMasks.prior old a
 else Z.land (PipelineZicsrMasks.prior old a) (PipelineZicsrMasks.hidden old a).
Lemma clear old a:PipelineZicsrMasks.visible old a <-> delta old a=0.
Proof. unfold PipelineZicsrMasks.visible,delta. destruct (PipelineZicsrMasks.wide old);reflexivity. Qed.
Lemma plain old a:bitSlice (word old 235483) 30 32<>2 ->
 ~In a [0x300;0x100;0x301;0x305;0x341;0x141] -> delta old a=0.
Proof.
 intros W H. unfold delta,PipelineZicsrMasks.wide,PipelineZicsrMasks.hidden.
 rewrite (proj2 (Z.eqb_neq _ _) W). cbn [In] in H.
 repeat match goal with |- context[if ?b then _ else _] =>
   match b with Z.eqb ?x ?y=>destruct (Z.eqb_spec x y) ;[exfalso;apply H;intuition congruence|] end end.
 apply Z.land_0_r.
Qed.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let rd:=bitSlice x 7 12.
Let a:=bitSlice x 20 32.
Let f:=PipelineZicsrRegisters.field a.

Lemma mip:f=Changing CsrPathAliasRead.MIP <-> a=0x344.
Proof.
 unfold f,PipelineZicsrRegisters.field. split;[|intros ->;reflexivity].
 destruct (find (fun g=>CsrPathReadFamily.address g=?a) PipelineZicsrRegisters.columns) as [g|] eqn:F;[|discriminate].
 intros ->. symmetry. exact (proj1 (Z.eqb_eq _ _) (proj2 (find_some _ _ F))).
Qed.
Lemma sip:f=Changing CsrPathAliasRead.SIP <-> a=0x144.
Proof.
 unfold f,PipelineZicsrRegisters.field. split;[|intros ->;reflexivity].
 destruct (find (fun g=>CsrPathReadFamily.address g=?a) PipelineZicsrRegisters.columns) as [g|] eqn:F;[|discriminate].
 intros ->. symmetry. exact (proj1 (Z.eqb_eq _ _) (proj2 (find_some _ _ F))).
Qed.

Definition gap:=CsrPathRequest.candidate x=true /\ rd<>0 /\ a<>0x344 /\ a<>0x144 /\ delta old a<>0.
Lemma outside:PipelineZicsrBypass.pending f=false <-> a<>0x344 /\ a<>0x144.
Proof. rewrite <-mip,<-sip. destruct f as [k|[]| | ];cbn [PipelineZicsrBypass.pending];intuition discriminate. Qed.
Lemma isolate:CsrPathRequest.candidate x=true -> (PipelineMipSampleGap.others env s j <-> ~gap).
Proof.
 intro K. unfold PipelineMipSampleGap.others,gap. fold old i x rd a f.
 rewrite K. pose proof outside as H. destruct (PipelineZicsrBypass.pending f);[intuition discriminate|].
 rewrite clear. destruct (Z.eq_dec (delta old a) 0);tauto.
Qed.
Definition remaining:=CsrPathRequest.candidate x=true ->
  CsrPathRequest.write x=true -> PipelineZicsrMasks.writes env s j.
Lemma split_fields:PipelineMipSampleGap.remaining env s j <-> ~gap /\ remaining.
Proof.
 unfold PipelineMipSampleGap.remaining,remaining. fold i x. split.
 - intro D. split.
   + intro G. exact (proj1 (isolate (proj1 G)) (proj2 (D (proj1 G))) G).
   + intro K. exact (proj1 (D K)).
 - intros [G D] K. exact (conj (D K) (proj2 (isolate K) G)).
Qed.
Lemma split_bank:
 (if CsrPathRequest.candidate x then PipelineZicsrIdle.result env s j else PipelineEventBefore.terminal (env j) old i) <->
 ~(gap \/ PipelineMipSampleGap.gap env s j \/ PipelineSeipSampleGap.gap env s j \/ PipelineSeipTerminal.ordinary env s j \/ PipelineSeipRead.retained env s j \/ PipelineSeipRead.gap env s j) /\ remaining.
Proof.
 unfold x,i,old. rewrite (PipelineMipSampleGap.split_bank env s j),split_fields. tauto.
Qed.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis O:PipelineZicsrRetire.operation env s j.
Hypothesis Y:PipelineZicsrPermit.normal env s j.

Lemma report:PipelineZicsrReturn.returned env s j <-> ~PipelineSeipSampleGap.gap env s j /\ ~PipelineMipSampleGap.gap env s j /\ ~gap.
Proof.
 rewrite (PipelineMipSampleGap.report _ _ _ _ L N O Y),isolate;[tauto|exact (proj1 (proj2 (proj2 O)))].
Qed.
Theorem data69:PhysicalEvent.passes st 69 <-> ~PipelineSeipSampleGap.gap env s j /\ ~PipelineMipSampleGap.gap env s j /\ ~gap.
Proof.
 unfold st. rewrite (PipelineMipSampleGap.data69 _ _ _ _ L N O Y),isolate;[tauto|exact (proj1 (proj2 (proj2 O)))].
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
 exact (proj2 (proj2 (proj1 (report _ _ _ _ L N O Y) R)) G).
Qed.
End Failure.

(* In the non-wide branch, the possible error bits come from six words.
   For status, replay removes all bits that cannot be stored. *)
Section Sources.
Variables (init:State) (env:nat->State) (s:nat->IFF) (k:nat).
Let old:=fst(s(S k)).
Hypothesis L:DutTrace.legal init env s (S k).
Hypothesis W:bitSlice (word old 235483) 30 32<>2.
Lemma normal a:delta old a=Z.land (PipelineZicsrMasks.prior old a) (PipelineZicsrMasks.hidden old a).
Proof. unfold delta,PipelineZicsrMasks.wide. now rewrite (proj2 (Z.eqb_neq _ _) W). Qed.
Lemma mstatus:delta old 0x300=Z.land (StatusShadow.data s (S k)) 0x8001e011.
Proof. rewrite normal. exact (StatusShadow.replay _ _ _ _ L). Qed.
Lemma sstatus:delta old 0x100=Z.land (StatusShadow.data s (S k)) 0x80000011.
Proof.
 rewrite normal.
 change (Z.land (Z.land (word old 235490) 0x800de133) 0x80000011=Z.land (StatusShadow.data s (S k)) 0x80000011).
 pose proof (StatusShadow.replay _ _ _ _ L) as H.
 apply (f_equal (fun z=>Z.land z 0x80000011)) in H.
 unfold StatusShadow.hidden,StatusShadow.written in H. cbn beta in H.
 rewrite <- !Z.land_assoc in H. rewrite <- Z.land_assoc. exact H.
Qed.
Lemma misa:delta old 0x301=Z.land (CsrNormalMisa.value_at s (S k)) 0x3c000000.
Proof.
 rewrite normal,<- (CsrNormalMisa.replay _ _ _ _ L ltac:(lia)). reflexivity.
Qed.
Lemma mtvec:delta old 0x305=Z.land (TrapNextVector.last_value s (S k) true) 2.
Proof. rewrite normal,<- (TrapNextVector.reconstruct_vector _ _ _ _ true L). reflexivity. Qed.
Lemma mepc:delta old 0x341=Z.land (word old 235484) 3.
Proof. rewrite normal. reflexivity. Qed.
Lemma sepc:delta old 0x141=Z.land (word old 235476)
 (if bitSlice (word old 235483) 2 3=?0 then 3 else 1).
Proof. rewrite normal. reflexivity. Qed.
End Sources.

End PipelineCsrReadGap.
