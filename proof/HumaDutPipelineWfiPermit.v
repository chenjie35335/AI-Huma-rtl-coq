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
From Huma Require Import HumaDutPipelineWfiGate HumaDutPipelineWfiEvent HumaDutFaultGate.
Module PipelineWfiPermit.
Definition access old:=PipelineWfiGate.denied (TrapLogic.mode old) (word old 235490)=false.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis T:LdEnable.trap old=false.
Hypothesis K:x=0x10500073.
Let A:=proj2 (EdgeRetire.active_iff _ _ _ _ L) E.
Definition normal:=~PipelineIrqAdmits.missed old /\ PipelineFetchReport.accepts old i=true /\ access old.
Theorem arbitration:CsrIrq.arbitration old st <-> normal.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj1 (orb_false_iff _ _) T) as [I S0].
 assert (IRQ:CsrIrq.taken old=PhysicalEvent.raised (CsrIrq.cause st) <-> ~PipelineIrqAdmits.missed old)
  by exact (iff_trans (IrqExact.presence_iff _ _ _ _ _ L E) (PipelineIrqAdmits.exact _)).
 assert (Z:CsrIrq.taken old=PhysicalEvent.raised (CsrIrq.cause st) -> word st 208728=0).
 { intro B. apply (LdStep.zero d st H 208728 160 14 ltac:(vm_compute;auto)).
   rewrite (LdStep.irq d st H A). exact (eq_trans (eq_sym B) I). }
 destruct (ModeTrace.captured _ _ _ _ L) as [M [_ Q]]. fold st old in M,Q.
 assert (Instr:LoadDecode.accepted st=true -> word st 209152=0x10500073).
 { intro V. unfold st. rewrite (PipelineZicsrPermit.instruction _ _ _ _ L E N V). exact K. }
 split.
 - intro B. destruct (CsrPathDenied.normal _ _ H old A B T) as [V G].
   refine (conj (proj1 IRQ (proj1 B)) (conj _ _)).
   + unfold old,i. rewrite <- (PipelineFetchReport.selected _ _ _ _ L).
     exact (PipelineTrapFence.fetch d st H V).
   + unfold access. rewrite <-M,<-Q. destruct (PipelineWfiGate.denied _ _) eqn:D;[|reflexivity].
     destruct (PipelineWfiEvent.illegal d st H A V (Instr V)) as (_&_&_&_&Y).
     rewrite D in Y. pose proof (PipelineWfiEvent.bad d st H Y) as Bad.
     rewrite <-(proj2 B I),S0 in Bad. discriminate.
 - intros (X&V&G). pose proof (proj2 IRQ X) as B. split;[exact B|]. intros _.
   unfold old,i in V. rewrite <- (PipelineFetchReport.selected _ _ _ _ L) in V.
   destruct (FaultFetch.clear d st H A (Z B) V) as (Acc&P&F).
   assert (Op:word st 209152 mod 128=115) by (rewrite (Instr Acc);reflexivity).
   destruct (FenceFaultMemory.clear d st H ltac:(lia)) as (J&R&U&W).
   destruct (PipelineWfiEvent.illegal d st H A Acc (Instr Acc)) as (Y0&Y1&Y2&Y3&Y).
   unfold access in G. rewrite M,Q,G in Y.
   pose proof (FaultGate.zero _ _ _ Y) as Y4.
   pose proof (FaultVector.clear d st H J R P Y0 Y1 Y2 U W Y3 Y4 F
      (FenceFaultBranch.clear d st H ltac:(lia))) as L0.
   unfold flag. rewrite L0,S0. reflexivity.
Qed.
End Step.
End PipelineWfiPermit.

