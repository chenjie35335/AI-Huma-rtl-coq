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
Module PipelineZicsrBlind.
Import CsrNormalPort CsrNormalBitMatch Bus PipelineZicsrStatusZero.
Lemma fields old pins a : (a=0x300 \/ a=0x100) ->
 (PipelineZicsrRetire.adjusted pins old a <-> Seip.stable pins old /\
 PipelineStatusDelta.dut (a=?0x300) (word old 235490) (word old 323818)=
 PipelineStatusDelta.reference (a=?0x300) (word old 235490) (PipelineZicsrRaw.result old)).
Proof.
 intro A. unfold PipelineZicsrRetire.adjusted,PipelineWideMasks.ok37.
 rewrite (proj2 (Z.eqb_neq a 0x344) ltac:(lia)). split.
 - intros (_&_&D&_&_&S0). exact (conj S0 (D A)).
 - intros [S0 E]. split.
   + unfold PipelineZicsrWideBank.agrees,PipelineZicsrWideBank.same. intuition congruence.
   + split;[intros f U;destruct A as [A|A];rewrite A in U;destruct f;discriminate|].
     refine (conj (fun _=>E) (conj _ (conj _ S0)));unfold PipelineWideMasks.ok38;intuition congruence.
Qed.

Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let a:=bitSlice x 20 32.
Let m:=a=?0x300.
Let q:=word old 235490.
Let c:=CsrNormalImmediate.command x.
Let mask:=if 4<=?LoadHistory.funct3 x then CsrNormalImmediate.zimm x else operand old.
Let f:=PipelineZicsrRegisters.field a.
Let prior:=if m then q else Z.land q 0x800de133.
Let y:=drive c mask prior.
Definition strip:=CsrPathRequest.write x && ((a=?0x300)||(a=?0x100)) && (bitSlice x 7 12=?0).
Definition normal:=Z.land y (fixed m)=Z.land q (fixed m) /\
 (m=true -> c<>3 -> Z.testbit mask 6=false) /\
 StatusBits.field (if m then y else q) 11 2<>2 /\
 Z.testbit y 31=(StatusBits.field (if m then q else y) 13 2=?3).
Definition result:=if strip then Seip.stable (env j) old /\
 (if PipelineZicsrBefore.wide old x then valid m q y (drive c mask 0) else normal)
 else PipelineZicsrStatusWrite.result env s j.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis O:PipelineZicsrRetire.operation env s j.
Hypothesis Y:PipelineZicsrPermit.normal env s j.
Hypothesis W:CsrPathRequest.write x=true.
Hypothesis A:a=0x300 \/ a=0x100.
Lemma six:Z.testbit q 6=false.
Proof.
 pose proof (CsrPathCommit.positive _ _ _ _ L (proj1 O)) as H.
 pose proof (DutEdge.previous _ _ _ _ L) as P. destruct j;[contradiction|exact (PipelineZicsrStatusBits.six _ _ _ _ P)].
Qed.
Lemma raw:word old 323818=y /\ PipelineZicsrRaw.result old=drive c mask 0.
Proof.
 destruct (PipelineZicsrExtWrite.commit _ _ _ _ L N O Y W) as [C U].
 change (ctrl old=c) in C. change (operand old=mask) in U.
 assert (D:read_csr old=prior).
 { assert (S0:PipelineZicsrSpecialWrite.special a=true) by (destruct A as [->| ->];reflexivity).
   pose proof (PipelineZicsrSpecialWrite.physical _ _ _ _ L N O Y W S0) as R. fold old i x a f in R.
   rewrite R. unfold prior,m,f. destruct A as [->| ->];reflexivity. }
 pose proof (CsrNormalPort.edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as R.
 change (word old 323818=drive (ctrl old) (operand old) (read_csr old)) in R.
 rewrite C,U,D in R. split;[exact R|]. unfold PipelineZicsrRaw.result. now rewrite C,U.
Qed.
Lemma usual:PipelineStatusDelta.agrees m q y <-> normal.
Proof.
 rewrite <-PipelineStatusDelta.exact,(PipelineZicsrStatusZero.exact _ _ _ _ six).
 unfold valid,normal. 
 assert (P:mpp_match m q y y <-> StatusBits.field (if m then y else q) 11 2<>2).
 { rewrite <-(both_mpp m q y y). exact (PipelineZicsrStatusBits.mpp_ok m q y). }
 assert (R:(m=true -> Z.testbit y 6=false) <-> (m=true -> c<>3 -> Z.testbit mask 6=false)).
 { destruct m eqn:M;[|intuition discriminate].
   unfold y,drive,prior. cbn beta iota.
   destruct (Z.eqb_spec c 2);[rewrite Z.lor_spec,six,orb_false_r;intuition congruence|].
   destruct (Z.eqb_spec c 3);[rewrite Z.land_spec,six,andb_false_r|];intuition congruence. }
 rewrite P,R. intuition.
Qed.
Lemma report:bitSlice x 7 12=0 ->
 (PipelineZicsrEndpoints.result env s j <-> Seip.stable (env j) old /\
 (if PipelineZicsrBefore.wide old x then valid m q y (drive c mask 0) else normal)).
Proof.
 intro Z.
 assert (G:PipelineZicsrEndpoints.registers env s j).
 { unfold PipelineZicsrEndpoints.registers,PipelineZicsrPlain.bypass. fold old i x. rewrite Z. exact I. }
 unfold PipelineZicsrEndpoints.result. rewrite <-PipelineZicsrPlain.bank_exact.
 unfold PipelineZicsrBefore.injection. fold old i x a.
 destruct raw as [D U]. rewrite W. destruct (PipelineZicsrBefore.wide old x).
 - rewrite (fields _ _ _ A),D,U. fold m q. rewrite (PipelineZicsrStatusZero.exact _ _ _ _ six).
   tauto.
 - assert (P:PipelineZicsrRetire.pending x=false).
   { unfold PipelineZicsrRetire.pending. fold a. destruct A as [->| ->];reflexivity. }
   rewrite P. change (PipelineZicsrSpecialWrite.ordinary old (env j) a /\
     PipelineZicsrEndpoints.registers env s j <-> Seip.stable (env j) old /\ normal).
   pose proof (PipelineZicsrStatusWrite.ordinary env s j A) as F. fold old i x a m q in F.
   rewrite F,D,usual. tauto.
Qed.
End Step.
Theorem exact init env s j (L:DutTrace.legal init env s (S j)) (N:StqFastTypeQNoA.rv32im s j)
 (O:PipelineZicsrRetire.operation env s j) (Y:PipelineZicsrPermit.normal env s j):
 PipelineZicsrEndpoints.result env s j <-> result env s j.
Proof.
 unfold result. destruct (strip env s j) eqn:B;[|exact (PipelineZicsrStatusWrite.exact _ _ _ _ L N O Y)].
 unfold strip in B. rewrite !andb_true_iff,orb_true_iff,!Z.eqb_eq in B.
 destruct B as [[W A] Z]. exact (report _ _ _ _ L N O Y W A Z).
Qed.
End PipelineZicsrBlind.
