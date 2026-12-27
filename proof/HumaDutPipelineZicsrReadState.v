From Huma Require Import HumaDutPipelineZicsrGrant.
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
From Huma Require Import HumaDutPipelinePassiveBank HumaDutPipelineSeipSurvivor
 HumaDutPipelineSeipRegister HumaDutPipelineSeipKnownBus HumaDutPipelineSeipOff
 HumaDutCsrPathRequest HumaDutCsrPathField HumaDutCsrPathHead HumaDutCsrPathCommit.
From Huma Require Import HumaDutPipelineZicsrRead HumaDutPipelineFenceNext HumaDutPipelineFenceRvc
 HumaDutMatchFtqLogic HumaDutEpcTrace HumaDutRedirect HumaDutNpcRob HumaDutLdStep.
From Huma Require Import HumaDutCsrPathMarkAddress.
From Huma Require Import HumaDutPipelineZicsrAddress HumaDutPipelineZicsrProducer
 HumaDutCsrPathReadFamily HumaDutCsrNormalReadResult HumaDutCsrPathGpr HumaDutCsrPathDenied
 HumaDutCsrNormalImmediate HumaDutArbReplay HumaDutUValue HumaDutRobDonePhysical
 HumaDutPipelineSeipProgress.
From Huma Require Import HumaDutPipelineZicsrValue HumaDutCsrPathHeld HumaDutCsrPathTrapHeld
 HumaDutCsrPathAliasRead HumaDutCsrPathReadBanks HumaDutCsrPathMachineHeld.
From Huma Require Import HumaDutCsrNormalMisa HumaDutCsrNormalMisaValue HumaDutStatusShadow
 HumaDutTrapNextVector HumaDutCsrPathCommit HumaDutCsrPathSStatus.

From Huma Require Import HumaDutPipelineZicsrRegisters HumaDutPipelineZicsrMasked HumaDutPipelineZicsrBypass
 HumaDutCsrPathReadValue HumaDutCsrPathMachineTail HumaDutIrqBits.
From Huma Require Import HumaDutPipelineZicsrView HumaDutPipelineZicsrSample HumaDutPipelineZicsrReturn HumaDutPipelineReturnNext HumaDutCsrPathMachineValue HumaDutCsrPathMachineHeld HumaDutGprOrigin HumaDutGprOriginMatch HumaDutPipelineGprReverse HumaDutGprData.
Module PipelineZicsrReadState.
Import CsrPathReadBanks CsrPathHeld CsrPathTrapHeld CsrPathMachineHeld CsrPathAliasRead CsrPathReadFamily.
Definition normal old f:=
 match f with
 | Stable (Shared (Trap MEPC)) => word old 235484 mod 4=0
 | Stable (Shared (Trap SEPC)) => word old 235476 mod (if bitSlice (word old 235483) 2 3=?0 then 4 else 2)=0
 | Stable (Machine MTVec) => Z.testbit (word old 235475) 1=false
 | Stable (Machine MISA) => Z.land (word old 235483) 0x3c000000=0
 | Stable (Machine MStatus) => StatusShadow.hidden (word old 235490)=0
 | SStatus => Z.land (word old 235490) 0x80000011=0
 | _ => True
 end.
Definition visible old f :=
 if PipelineZicsrBypass.pending f then True else
 if bitSlice (word old 235483) 30 32=?2 then value_at old f=0 else normal old f.
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let f:=PipelineZicsrRegisters.field (bitSlice x 20 32).
Definition returned:=bitSlice x 7 12<>0 ->
 if PipelineZicsrBypass.pending f then PipelineZicsrSample.sample s j i f=value_at old f
 else visible old f.
Hypothesis L:DutTrace.legal start env s (S j).
Lemma capture:word st 232775=word old 235483 /\ flag st 72518=(bitSlice (word old 235483) 2 3=?0).
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (DutEdge.at_edge _ _ _ _ L) as (p&Q&U).
 assert (W:word st 232775=word old 235483) by exact (CsrPathMachineValue.captured p old st CsrPathMachineHeld.MISA Q U).
 split;[exact W|]. rewrite (PipelineReturnNext.length d st H),W. reflexivity.
Qed.
Lemma view g:PipelineZicsrView.visible old st g=visible old g.
Proof.
 unfold PipelineZicsrView.visible,PipelineZicsrView.normal. rewrite (proj1 capture),(proj2 capture).
 reflexivity.
Qed.
Theorem result:PipelineZicsrReturn.returned env s j <-> returned.
Proof.
 unfold PipelineZicsrReturn.returned,returned. fold st old i x f. rewrite view. reflexivity.
Qed.
End Trace.
End PipelineZicsrReadState.
