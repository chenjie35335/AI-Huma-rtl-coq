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
Module PipelineZicsrPermit.
Definition access old x:=
 let a:=bitSlice x 20 32 in
 CsrPathPermit.deny a (TrapLogic.mode old) (word old 235490)
   (CsrPathAccess.ro a && CsrPathRequest.write x)=false.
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
Hypothesis K:CsrPathRequest.candidate x=true.
Let A:=proj2 (EdgeRetire.active_iff _ _ _ _ L) E.
Definition normal:=~PipelineIrqAdmits.missed old /\ PipelineFetchReport.accepts old i=true /\ access old x.
Lemma instruction:LoadDecode.accepted st=true -> word st 209152=x.
Proof.
 intro V. pose proof (LoadFetch.fetch _ _ _ _ L A) as F. fold st i in F. rewrite V in F.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as B. unfold st,i in F.
 rewrite (FetchLine.previous _ _ _ _ _ L B),(Sequential.instruction _ _ _ _ _ (DutEdge.previous _ _ _ _ L) B) in F.
 exact (eq_trans F (eq_sym (proj2 (PipelineWidth.instruction _ _ _ _ L N E)))).
Qed.
Theorem arbitration:CsrIrq.arbitration old st <-> normal.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj1 (orb_false_iff _ _) T) as [I S0].
 assert (IRQ:CsrIrq.taken old=PhysicalEvent.raised (CsrIrq.cause st) <-> ~PipelineIrqAdmits.missed old)
  by exact (iff_trans (IrqExact.presence_iff _ _ _ _ _ L E) (PipelineIrqAdmits.exact _)).
 assert (Z:CsrIrq.taken old=PhysicalEvent.raised (CsrIrq.cause st) -> word st 208728=0).
 { intro B. apply (LdStep.zero d st H 208728 160 14 ltac:(vm_compute;auto)).
   rewrite (LdStep.irq d st H A). exact (eq_trans (eq_sym B) I). }
 assert (D:LoadDecode.accepted st=true -> (flag st 224016=false <-> access old x)).
 { intro V. pose proof (instruction V) as X.
   assert (B:CsrPathField.kind (word st 209152)) by (rewrite X;exact (proj1 (CsrPathRequest.code _) K)).
   destruct (PipelineCsrEcall.clear _ _ H B) as (_&_&_&_&G).
   destruct (ModeTrace.captured _ _ _ _ L) as [M [_ Q]]. fold st old in M,Q.
   unfold st in M,Q,X |- *. rewrite (PipelineZicsrGate.gate _ _ H A V B G),(CsrPathField.address _ _ H B A V),M,Q,X. reflexivity. }
 split.
 - intro B. destruct (CsrPathDenied.normal _ _ H old A B T) as [V G].
   refine (conj (proj1 IRQ (proj1 B)) (conj _ (proj1 (D V) G))).
   unfold old,i. rewrite <- (PipelineFetchReport.selected _ _ _ _ L).
   apply (NpcFetch.page_checked d st H A (Z (proj1 B))).
   apply (LdStep.zero d st H 99521 831 429 ltac:(vm_compute;auto)).
   rewrite <-(proj2 B I). exact S0.
 - intros [M [V G]]. pose proof (proj2 IRQ M) as B. split;[exact B|]. intros _.
   unfold old,i in V. rewrite <- (PipelineFetchReport.selected _ _ _ _ L) in V.
   destruct (FaultFetch.clear d st H A (Z B) V) as [F [P Q]].
   assert (C:CsrPathField.kind (word st 209152)) by (rewrite (instruction F);exact (proj1 (CsrPathRequest.code _) K)).
   pose proof (proj2 (PipelineZicsrTop.codes env s j K)) as Op.
   fold i x in Op. rewrite <-(instruction F) in Op.
   destruct (FenceFaultMemory.clear d st H ltac:(lia)) as (J&R&U&W).
   destruct (PipelineCsrEcall.clear _ _ H C) as (Y0&Y1&Y2&Y3&_).
   pose proof (FaultVector.clear d st H J R P Y0 Y1 Y2 U W Y3
      (PipelineZicsrLegal.clear _ _ H C (proj2 (D F) G)) Q
      (FenceFaultBranch.clear d st H ltac:(lia))) as L0.
   unfold flag. rewrite L0,S0. reflexivity.
Qed.
End Step.
End PipelineZicsrPermit.
