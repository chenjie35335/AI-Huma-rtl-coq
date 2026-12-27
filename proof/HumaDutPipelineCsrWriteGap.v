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
Module PipelineCsrWriteGap.
Import Bus CsrPathAliasWindow CsrPathReadFamily.
Local Open Scope Z_scope.
Import PipelineZicsrMasks CsrNormalBitMatch.
(* Conflicts on preserved bits and conflicts on written bits are disjoint. *)
Definition kept_bits a y q:=
 if a=?0x301 then Z.lxor y q
 else Z.lxor (Z.land y (preserve a)) (if a=?0x141 then 0 else Z.land q (preserve a)).
Definition uncovered q u:=Z.lxor (Z.land q u) q.
Definition rmw a q c u:=
 if negb (a=?0x301) && ((c=?2)||(c=?3)) then uncovered (Z.land q (writable a)) u else 0.
Definition half old a q c u:=
 if (a=?0x141) && compression_off old && reads c 1 u && Z.testbit q 1 then 2 else 0.
Lemma hold a y q:kept a y q <-> kept_bits a y q=0.
Proof. unfold kept,kept_bits. destruct (a=?0x301);rewrite Z.lxor_eq_0_iff;reflexivity. Qed.
Lemma extra a q c u:
 (a<>0x301 -> (c=?2)||(c=?3)=true -> covers q u (writable a)) <-> rmw a q c u=0.
Proof.
 unfold rmw,uncovered,covers. destruct (Z.eqb_spec a 0x301);cbn [negb andb];[tauto|].
 destruct ((c=?2)||(c=?3));[rewrite Z.lxor_eq_0_iff;tauto|intuition discriminate].
Qed.
Lemma bit1 old a q c u:
 (a=0x141 -> compression_off old=true -> reads c 1 u=true -> Z.testbit q 1=false) <-> half old a q c u=0.
Proof.
 unfold half. destruct (Z.eqb_spec a 0x141);[|cbn [andb];tauto].
 destruct (compression_off old),(reads c 1 u),(Z.testbit q 1);cbn [andb];intuition discriminate.
Qed.
(* Bit 11 records the low MPP bit corrected when MPP=2. *)
Definition bad_mode x:=if StatusBits.field x 11 2=?2 then 0x800 else 0.
Definition sd y z:=if Bool.eqb (Z.testbit y 31) (StatusBits.field z 13 2=?3) then 0 else 0x80000000.
Definition extra6 (m:bool) z:=if m && Z.testbit z 6 then 0x40 else 0.
Definition mode_delta (m:bool) x y z:=
 if m then if Bool.eqb (Z.testbit y 11) (Z.testbit (PipelineStatusWarl.mpp (StatusBits.field z 11 2)) 0)
           then 0 else 0x800
 else bad_mode x.
Lemma mode_zero x:bad_mode x=0 <-> StatusBits.field x 11 2<>2.
Proof. unfold bad_mode. destruct (Z.eqb_spec (StatusBits.field x 11 2) 2);intuition discriminate. Qed.
Lemma sd_zero y z:sd y z=0 <-> Z.testbit y 31=(StatusBits.field z 13 2=?3).
Proof. unfold sd. destruct (Z.testbit y 31),(StatusBits.field z 13 2=?3);intuition discriminate. Qed.
Lemma extra_zero m z:extra6 m z=0 <-> (m=true -> Z.testbit z 6=false).
Proof. unfold extra6. destruct m,(Z.testbit z 6);intuition discriminate. Qed.
Lemma mpp_zero m x y z:mode_delta m x y z=0 <-> PipelineZicsrStatusZero.mpp_match m x y z.
Proof.
 unfold mode_delta,PipelineZicsrStatusZero.mpp_match. destruct m;[|apply mode_zero].
 destruct (Z.testbit y 11),(Z.testbit (PipelineStatusWarl.mpp (StatusBits.field z 11 2)) 0);intuition discriminate.
Qed.
Definition fixed_bits m y x:=Z.land (Z.lxor y x) (PipelineZicsrStatusZero.fixed m).
Definition wide_bits m x y z:=
 Z.lor (fixed_bits m y x) (Z.lor (Z.land (Z.lxor y z) (PipelineZicsrStatusZero.shared m))
 (Z.lor (extra6 m z) (Z.lor (mode_delta m x y z) (sd y (if m then x else z))))).
Lemma wide_zero m x y z:wide_bits m x y z=0 <-> PipelineZicsrStatusZero.valid m x y z.
Proof.
 unfold wide_bits,fixed_bits,PipelineZicsrStatusZero.valid.
 rewrite !Z.lor_eq_0_iff,!PipelineZicsrIdle.zero,extra_zero,mpp_zero,sd_zero. reflexivity.
Qed.
Definition normal_bits (m:bool) x y c u:=
 Z.lor (fixed_bits m y x) (Z.lor (if c=?3 then 0 else extra6 m u)
 (Z.lor (bad_mode (if m then y else x)) (sd y (if m then x else y)))).
Lemma normal_zero m x y c u:normal_bits m x y c u=0 <->
 Z.land y (PipelineZicsrStatusZero.fixed m)=Z.land x (PipelineZicsrStatusZero.fixed m) /\
 (m=true -> c<>3 -> Z.testbit u 6=false) /\
 StatusBits.field (if m then y else x) 11 2<>2 /\
 Z.testbit y 31=(StatusBits.field (if m then x else y) 13 2=?3).
Proof.
 unfold normal_bits,fixed_bits.
 rewrite !Z.lor_eq_0_iff,PipelineZicsrIdle.zero,mode_zero,sd_zero.
 destruct (Z.eqb_spec c 3);[tauto|rewrite extra_zero;tauto].
Qed.
Definition returned_bits (m:bool) x c u:=
 let y:=drive c u (if m then x else Z.land x 0x800de133) in
 if m then Z.lor (if c=?3 then 0 else Z.land u 0x8001e051) (bad_mode y)
 else Z.lor (fixed_bits false y x) (Z.lor (bad_mode x) (sd y y)).
Lemma returned_zero m x c u:returned_bits m x c u=0 <-> PipelineZicsrStatusWrite.valid m x c u.
Proof.
 unfold returned_bits,PipelineZicsrStatusWrite.valid,fixed_bits. destruct m;cbv zeta.
 - rewrite Z.lor_eq_0_iff,mode_zero. destruct (Z.eqb_spec c 3);tauto.
 - rewrite !Z.lor_eq_0_iff,PipelineZicsrIdle.zero,mode_zero,sd_zero. reflexivity.
Qed.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).

Let a:=bitSlice x 20 32.
Let q:=prior old a.
Let c:=CsrNormalImmediate.command x.
Let u:=if 4<=?LoadHistory.funct3 x then CsrNormalImmediate.zimm x else CsrNormalPort.operand old.
Let y:=CsrNormalBitMatch.drive c u q.
Let pending:=(a=?0x344)||(a=?0x144).
Let special:=(a=?0x300)||(a=?0x100).
Let m:=(a=?0x300).
Let z:=word old 235490.
Let v:=drive c u (if m then z else Z.land z 0x800de133).
Definition status_bits:=if bitSlice x 7 12=?0 then
   if PipelineZicsrBefore.wide old x then wide_bits m z y (drive c u 0)
   else normal_bits m z v c u
  else returned_bits m z c u.
Lemma status_zero:status env s j <-> status_bits=0.
Proof.
 unfold status,status_bits. fold old i x a q c u y m z.
 destruct (bitSlice x 7 12=?0);[|symmetry;apply returned_zero].
 destruct (PipelineZicsrBefore.wide old x);symmetry;[apply wide_zero|rewrite normal_zero;reflexivity].
Qed.
Definition delegation:=Z.lor (Z.land (Z.lxor y q) 0xffff4400)
 (if wide old && ((c=?2)||(c=?3)) then uncovered (Z.land q 0xbbff) u else 0).
Lemma delegation_zero:delegated env s j <-> delegation=0.
Proof.
 unfold delegated,delegation,uncovered,covers. fold old i x a q c u y.
 rewrite Z.lor_eq_0_iff,PipelineZicsrIdle.zero.
 destruct (wide old),((c=?2)||(c=?3));cbn [andb];[rewrite Z.lxor_eq_0_iff;tauto|..];intuition discriminate.
Qed.
Definition vector:=Z.lor (kept_bits a y q)
  (if PipelineZicsrBefore.wide old x then rmw a q c u else half old a q c u).
Definition direct:=if wide old && negb (c=?1) then uncovered q u else 0.
Definition delta:=if pending then 0 else if PipelineZicsrTail.group a then vector
 else if special then status_bits else if a=?0x302 then delegation else direct.
Lemma tail_zero:tail env s j <-> vector=0.
Proof.
 unfold tail,vector,extended,ordinary. fold old i x a q c u y.
 rewrite Z.lor_eq_0_iff. destruct (PipelineZicsrBefore.wide old x).
 - rewrite hold,extra. reflexivity.
 - rewrite hold,bit1. reflexivity.
Qed.
Lemma plain_zero:plain env s j <-> direct=0.
Proof.
 unfold plain,direct,uncovered. fold old i x a q c u.
 destruct (wide old);[|cbn [andb];intuition discriminate].
 destruct (Z.eqb_spec c 1);cbn [andb negb];[tauto|rewrite Z.lxor_eq_0_iff;tauto].
Qed.
Definition rest:=if pending then PipelineZicsrExtWrite.reduced env s j
 else Seip.stable (env j) old.
Lemma isolate:writes env s j <-> delta=0 /\ rest.
Proof.
 unfold writes,delta,rest. fold old i x a pending special.
 destruct pending;[tauto|]. destruct (PipelineZicsrTail.group a);[rewrite tail_zero;tauto|].
 destruct special;[rewrite status_zero;tauto|]. destruct (a=?0x302);[rewrite delegation_zero;tauto|rewrite plain_zero;tauto].
Qed.
Definition gap:=CsrPathRequest.candidate x=true /\ CsrPathRequest.write x=true /\ delta<>0.
Definition remaining:=CsrPathRequest.candidate x=true -> CsrPathRequest.write x=true -> rest.
Lemma split_fields:PipelineCsrReadGap.remaining env s j <-> ~gap /\ remaining.
Proof.
 unfold PipelineCsrReadGap.remaining,gap,remaining. fold i x. rewrite isolate.
 generalize rest. destruct (Z.eq_dec delta 0);tauto.
Qed.
Lemma split_bank:
 (if CsrPathRequest.candidate x then PipelineZicsrIdle.result env s j else PipelineEventBefore.terminal (env j) old i) <->
 ~(gap \/ PipelineCsrReadGap.gap env s j \/ PipelineMipSampleGap.gap env s j \/ PipelineSeipSampleGap.gap env s j \/ PipelineSeipTerminal.ordinary env s j \/ PipelineSeipRead.retained env s j \/ PipelineSeipRead.gap env s j) /\ remaining.
Proof.
 unfold x,i,old. rewrite (PipelineCsrReadGap.split_bank env s j),split_fields. tauto.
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
 unfold result in P. fold i x in P. rewrite W in P. exact (D (proj1 (proj1 isolate (proj1 P)))).
Qed.
End Step.

End PipelineCsrWriteGap.
