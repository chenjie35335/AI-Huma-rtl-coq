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

From Huma Require Import HumaDutSequential HumaDutStqFastOrigin HumaDutStqStaOrigin
 HumaDutStqStaWitness HumaDutStqFastCombined HumaDutStqDataVersion HumaDutStqTrace
 HumaDutSqNextReplay HumaDutSqNextPermit HumaDutSqNextGeneration HumaDutMatchRobPath
 HumaDutSqNormal HumaDutMemStep HumaDutUpstream HumaDutStoreBus HumaDutStoreTrace
 HumaDutLdStep HumaDutLdEnable HumaDutLdRefine HumaDutLoadTrace HumaDutSlotsBank2
 HumaDutCapture3 HumaDutSlotsBank3 HumaDutCapture2 HumaDutCapture1 HumaDutSlotsBank1 HumaDutNoWrite HumaDutCommit HumaDutStqFastCode HumaDutStqFastSingle HumaDutStqFastPayload HumaDutStqFastOutputs HumaDutStqFastChecker HumaDutStoreLanes
 HumaDutDestTrace HumaDutStoreDecode HumaDutStoreDecodeData HumaDutLoadAddress HumaStore HumaDutGprNoRd.
From Huma Require Import HumaDutStqFastTypeAlu HumaDutNormalBank HumaDutCsrRoute HumaDutCsrNormalMasks
 HumaDutGprPositiveLookup HumaDutGprOriginCommit HumaDutStqFastTypeNormal
 HumaDutGprOriginMatch HumaDutRefinement HumaDutGprArithmetic HumaDutResultRd
 HumaDutUValue HumaDutExLoadReplay.
From Huma Require Import HumaDutPipelineBranch HumaDutPipelineNoWrite HumaDutPipelineLoad
 HumaDutPipelineWidth HumaDutNpcDeepJalRecOperands HumaDutNpcDeepLdControl HumaDutNpcDeepLdFlow
 HumaDutNpcDeepVector HumaDutNpcDeepRob HumaDutNpcDeepRaw HumaDutNpcDeepJointIsolation
 HumaDutStqFastTypeQNoA HumaDutGprDispatch HumaDutGprPacket HumaDutRdStep HumaDutRobDonePhysical
 HumaDutFrontRetired HumaDutFrontTranslation HumaDutCsrPathExact HumaDutIrqExact HumaDutSharedIssue.
From Huma Require Import HumaDutPipelineJump HumaDutGprPositive HumaDutNpcDeepLdPolicy HumaDutNpcDeepLdBrControl.
From Huma Require Import HumaDutOrdinaryEntry HumaDutPipelineFlow HumaDutPipelineDirect
 HumaDutPipelineNormal HumaDutPipelineBruBusyFault HumaDutIrqWinner.
From Huma Require Import HumaDutPipelineBruBusyWitness HumaDutPipelineBruBusyChecker
 HumaDutPipelineBruBusyRoute HumaDutPipelineWalk HumaDutKnownMismatch HumaDutNpcDeepRecord.
From Huma Require Import HumaDutPipelineTranslatedBranch HumaDutPipelineZicsrWalk
 HumaDutPipelineWalkContract HumaDutWalkNextMode HumaDutPipelineConsumer.
From Huma Require Import HumaDutPipelineBranchRecords HumaDutPipelineIrqTarget
 HumaDutSeqBranches HumaDutSeqTotal HumaDutNpcNextStep.
From Huma Require Import HumaDutPipelineBranchTarget HumaDutPipelineRetirement.
Import PipelineBranchTarget.
Module PipelineBranchIndependent.
Import PipelineBruBusyWitness.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis B:PipelineBranch.supported x.
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Let Active:=proj2 (EdgeRetire.active_iff _ _ _ _ L) E.
Hypothesis Port:PhysicalEvent.passes st 25.
Lemma port:PhysicalEvent.passes st 24 <-> PipelineBranchTarget.target old st i.
Proof.
 destruct (proj1 (PipelineBruBusyFault.port _ _ _ _ L E N0 F I B) Port) as [Ft Al].
 pose proof (PipelineBranchRecords.clear _ _ _ _ L E N0 F I B Ft Al) as C.
 destruct (PipelineFlow.entry _ _ _ _ L E C) as [T Arb].
 pose proof (proj2 (OrdinaryEntry.quiet _ _ _ _ L E F I)) as IRQ.
 pose proof (proj2 (proj2 C)) as Trap.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as Bound.
 pose proof (GprOriginCommit.dispatched _ _ _ _ i L Bound E
    (SharedIssue.consistent _ _ _ _ i P (or_intror (FrontRetired.history _ _ _ _ P N)))) as X.
 fold x in X. pose proof (proj1 B) as K. rewrite <- X in K.
 pose proof (proj2 (PipelineBranch.classify _ _ _ _ L E N T K)) as Ctrl.
 destruct (proj1 (orb_false_iff _ _) T) as [TI TS].
 pose proof (SeqFetch.decoded _ _ _ _ L Active IRQ Trap) as Dec.
 rewrite (SeqBranches.normal _ _ _ _ L Active IRQ Trap),(SeqTotal.normal _ _ _ _ L Active IRQ Trap) in Dec.
 pose proof (NpcNextStep.normal _ _ _ _ L Active Arb TI TS) as Y.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (NpcFetch.normal_fetch d st H Active IRQ Trap) as Accept.
 pose proof (PipelineIrqTarget.pc_exact _ _ _ _ L Active) as Check.
 fold old st i in Ctrl,Dec,IRQ,Trap,Y,Check.
 rewrite Check. unfold PhysicalPc.result,PipelineBranchTarget.target.
 unfold st,i. rewrite (Capture.previous _ _ _ _ _ _ _ L nextpc_ff),
   (Capture.previous _ _ _ _ _ _ _ L pc_ff),(NpcTrace.on_trace _ _ _ _ _ P Bound).
 fold old st i. rewrite <- Y. unfold Npc.result,SeqTotal.successor.
 rewrite F,Ctrl,IRQ,Trap,Accept,Dec.
 destruct (SeqTotal.taken old st i);reflexivity.
Qed.
Theorem source:PipelineBruBusyChecker.sources s j x -> PipelineBranchTarget.target old st i.
Proof.
 intro Src. apply (proj1 port).
 destruct (proj1 (PipelineBruBusyFault.port _ _ _ _ L E N0 F I B) Port) as [Ft Al].
 pose proof (PipelineBranchRecords.clear _ _ _ _ L E N0 F I B Ft Al) as C.
 exact (PipelineFlow.next _ _ _ _ L E (PipelineBruBusyChecker.route _ _ _ _ L E N0 C B Src)).
Qed.
Theorem target:PipelineRetirement.independent env s j=true -> PipelineBranchTarget.target old st i.
Proof.
 intro D. exact (source (PipelineRetirement.branch_source _ _ _ (or_intror D) B)).
Qed.
End Run.
End PipelineBranchIndependent.
