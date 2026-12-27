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
Module PipelineZicsrBefore.
Import PipelineZicsrRetire.
Definition matches old a:=
 (a=0x341 -> CsrNormalPort.result old mod 4=CsrNormalPort.read_csr old mod 4) /\
 (a=0x141 -> CsrNormalPort.result old mod 2=0) /\
 (a=0x141 -> (bitSlice (word old 235483) 2 3=?0)=true ->
   CsrNormalBitMatch.reads (CsrNormalPort.ctrl old) 1 (CsrNormalPort.operand old)=true ->
   Z.testbit (CsrNormalPort.read_csr old) 1=false).
Definition masks old a:=
 (a=0x302 -> PipelineZicsrDelegate.warl old) /\
 (a=0x305 -> Z.testbit (word old 323818) 1=Z.testbit (word old 235475) 1) /\
 (a=0x300 \/ a=0x100 -> PipelineStatusDelta.agrees (a=?0x300) (word old 235490) (word old 323818)) /\
 matches old a.
Definition retained pins prev :=
 PipelineZicsrBankPrior.retained prev /\ PipelineZicsrReadTrap.unchanged prev /\
 PipelineStaleMasks.ok33 prev /\ PipelineStaleMasks.ok38 prev /\
 PipelineZicsrReadPending.same_bits pins prev.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Definition wide old x:=(bitSlice (word old 235483) 30 32=?2) && negb (CsrNormalImmediate.command x=?1).
Definition injection:=if CsrPathRequest.write x then
 (if wide old x then adjusted (env j) old (bitSlice x 20 32) else if pending x then PipelineZicsrPending.synchronized (env j) old x
 else PipelineZicsrSide.kept old (bitSlice x 20 32) /\ masks old (bitSlice x 20 32) /\ Seip.stable (env j) old)
 else if flag old 57254 then retained (env j) old else Seip.stable (env j) old.
Definition result:=injection /\ PipelineZicsrReadState.returned env s j.
Hypothesis L:DutTrace.legal init env s (S j).
Lemma prior:PipelineZicsrRetire.injection env s j <-> injection.
Proof.
 destruct (PipelineZicsrReadState.capture _ _ _ _ L) as [W C]. fold old st in W,C.
 unfold PipelineZicsrRetire.injection,injection. fold old st i x.
 destruct (CsrPathRequest.write x).
 - unfold PipelineZicsrRetire.wide,PipelineZicsrRetire.masks,PipelineZicsrEpc.matches.
   rewrite W,C. reflexivity.
 - unfold PipelineZicsrReadOnly.agrees,PipelineZicsrReadOnly.retained. fold old st.
   destruct (flag old 57254);[|reflexivity]. apply and_iff_compat_r.
   exact (PipelineZicsrBankPrior.exact _ _ _ _ L).
Qed.
Lemma report:PipelineZicsrRetire.injection env s j /\ PipelineZicsrReturn.returned env s j <-> result.
Proof. unfold result. rewrite prior,(PipelineZicsrReadState.result _ _ _ _ L). reflexivity. Qed.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis O:PipelineZicsrRetire.operation env s j.
Theorem ports:PipelineZicsrRetire.ports s j <-> PipelineZicsrPermit.normal env s j /\ result.
Proof. rewrite (PipelineZicsrRetire.exact _ _ _ _ L N O). unfold effects. now rewrite report. Qed.
Theorem bank (A:CsrIrq.arbitration old st):
 (forall n,(26<=n<=61)%nat -> PhysicalEvent.passes st n) <-> injection.
Proof. exact (iff_trans (PipelineZicsrRetire.bank _ _ _ _ L N O A) prior). Qed.
Theorem registers (A:CsrIrq.arbitration old st):
 (forall n,(67<=n<=70)%nat -> PhysicalEvent.passes st n) <-> PipelineZicsrReadState.returned env s j.
Proof.
 destruct O as (E&T&K&Rest).
 exact (iff_trans (PipelineZicsrReturn.registers _ _ _ _ L E N T A K
   (Rest (proj1 (PipelineZicsrPermit.arbitration _ _ _ _ L E N T K) A)))
   (PipelineZicsrReadState.result _ _ _ _ L)).
Qed.
End Trace.
End PipelineZicsrBefore.
