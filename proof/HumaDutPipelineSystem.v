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
From Huma Require Import HumaDutPipelineZicsrWalk HumaDutPipelineWalkContract
 HumaDutPipelineStable HumaDutWalkNextMode HumaDutPipelineTrapEvent HumaDutRobFlags
 HumaDutPipelineSystemGpr HumaDutFence.
Module PipelineSystem.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis T:LdEnable.trap old=false.
Hypothesis Key:LoadHistory.key x=115.
Hypothesis Off:GprOrigin.get (GprOrigin.source s j i) GprOriginCert.Permit=0.
Lemma plain:FenceFetch.sf_key x<>0x12000073 -> FenceTrace.contract st i.
Proof.
 intro Bad. apply (FenceFetch.contract _ _ _ _ L E). intros _ _.
 change (FenceFetch.decoded (fst(s j)) i (FetchLine.instruction (fst(s j)) i)).
 rewrite (Sequential.instruction _ _ _ _ i (DutEdge.previous _ _ _ _ L) (proj1 (Slots.on_trace _ _ _ _ L))).
 pose proof (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) as X. fold i x in X. rewrite <-X.
 split;[congruence|]. split;congruence.
Qed.
Theorem assemble (Next Bank:Prop):
 (CsrIrq.arbitration old st -> FenceTrace.contract st i) ->
 (CsrIrq.arbitration old st -> (PhysicalEvent.passes st 24 <-> Next)) ->
 (CsrIrq.arbitration old st -> ((forall n,(26<=n<=61)%nat -> PhysicalEvent.passes st n) <-> Bank)) ->
 (PhysicalChecker.checked st <-> CsrIrq.arbitration old st /\
   WalkMode.records old st i /\ Next /\ Bank).
Proof.
 intros Fence Target CSR.
 pose proof (proj1 (proj1 (orb_false_iff _ _) T)) as I.
 split.
 - intro C. assert (A:CsrIrq.arbitration old st).
   { apply (proj1 (PipelineTrapEvent.arbitration _ _ _ _ L E)).
     split;[exact (PipelineStable.checker_port _ 25%nat C ltac:(lia))|exact (PipelineStable.checker_port _ 26%nat C ltac:(lia))]. }
   refine (conj A (conj (proj1 (PipelineZicsrWalk.bridge _ _ _ _ L E A I) _)
     (conj (proj1 (Target A) (PipelineStable.checker_port _ 24%nat C ltac:(lia))) (proj1 (CSR A) _)))).
   + apply (PipelineWalkContract.reverse _ _ _ _ L (proj2 (EdgeRetire.active_iff _ _ _ _ L) E)).
     intros n H. exact (PipelineStable.checker_port _ n C ltac:(lia)).
   + intros n H. exact (PipelineStable.checker_port _ n C ltac:(lia)).
 - intros (A&W&V&G). apply (PhysicalChecker.assemble _ _ _ _ L). intro Ev.
   refine (conj (proj1 (PipelineWidth.instruction _ _ _ _ L N E))
     (conj (proj2 (PipelineZicsrWalk.bridge _ _ _ _ L E A I) W)
      (conj (Fence A) _))).
   intros n H. destruct (le_dec 67 n).
   { exact (PipelineSystemGpr.registers _ _ _ _ L E N Key Off n ltac:(lia)). }
   destruct (le_dec 26 n).
   + exact (proj2 (CSR A) G n ltac:(lia)).
   + destruct (Nat.eq_dec n 25) as [->|H25].
     { exact (proj1 (proj2 (PipelineTrapEvent.arbitration _ _ _ _ L E) A)). }
     destruct (Nat.eq_dec n 24) as [->|H24];[exact (proj2 (Target A) V)|].
     assert (O:x mod 128=115) by (rewrite <-PipelineFenceDecode.low,Key;reflexivity).
     exact (PipelineZicsrPorts.non_memory _ _ _ _ L E N T A ltac:(fold i x;lia)
        ltac:(fold i x;lia) ltac:(fold i x;lia) n ltac:(lia)).
Qed.
End Step.
End PipelineSystem.
