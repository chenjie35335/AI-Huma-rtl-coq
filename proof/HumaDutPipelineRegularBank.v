From Coq Require Import List ZArith Bool Lia PrimString Permutation.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs declsVModuleDecl.

From Huma Require Import HumaDutEnvironment HumaDutRefinement HumaDutValidation
 HumaDutCheckerOnly HumaDutChecker.
From Huma Require Import HumaDutPipelineDualChecker HumaDutPipelineBruBusyFault
 HumaDutPipelineBruBusyChecker HumaDutPipelineMemoryChecker HumaDutPipelinePulseEvidence
 HumaDutPipelinePulseFinal HumaDutPipelinePulseStore HumaDutPipelineIrqTarget
 HumaDutPipelineDirect HumaDutPipelineBranch HumaDutPipelineWalk HumaDutPipelineFetchReport
 HumaDutPipelineLoadChecker HumaDutPipelineLoadChosen HumaDutPipelineLoadReport HumaDutPipelineStoreReport
 HumaDutKnownMismatch HumaDutGprPositiveLookup HumaDutStqFastTypeQNoA HumaDutStqProtocol
 HumaDutLoadHistory HumaDutGprOrigin HumaDutGprOriginMatch HumaDutSlots HumaDutPriority
 HumaDutBus HumaDutIrqWinner HumaDutFaultData HumaDutFetchValid HumaDutCsrEvent
 HumaDutTrapNextAdmits HumaDutTrapNextVector HumaDutTrapNextEpc HumaDutSeip
 HumaDutSafety HumaDutEdge HumaDutFrame HumaDutWbRobRetained HumaDutResetFifthSafe.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutPipelineTrapTop HumaDutStqStaMode HumaDutReadTrace
 HumaDutEdgeRetire HumaDutRetirement HumaDutPipelineStoreChecker.
From Huma Require Import HumaDutCsrIrq.
From Huma Require Import HumaDutPipelineClosure HumaDutPipelineEpochScan HumaDutPipelineLoadHazard
 HumaDutPipelineStoreWindow HumaDutPipelineStoreResidency HumaDutPipelineLoadGuarded
 HumaDutCsrPathCommand HumaDutRobDoneSpan HumaDutPipelineLoadEqual HumaDutPipelineEpochService.
From Huma Require Import HumaDutLoadCore HumaDutStqFastTypeStore HumaDutNpcDeepVector.
Import LoadLogic.
From Huma Require Import HumaDutPipelineRetirement HumaDutPipelineBruBusyStable
 HumaDutPipelineLoadCommon HumaDutPipelinePassive HumaDutNormalBank HumaDutSequential
 HumaDutPipelineSv32Store HumaDutPipelineStoreMasks HumaDutPipelineStoreStrobe
 HumaDutStqFastTypeQBSingleChecker HumaDutPipelineStoreFault HumaDutPipelineIntegerReport
 HumaDutPipelineArithmetic HumaDutArithmetic HumaDutFrontTranslation HumaDutFrontRetired
 HumaDutWalkNextMode HumaDutCsrPathExact.
From Huma Require Import HumaDutNpcDeepRob.
From Huma Require Import HumaDutWalkNextBareFtq HumaDutPipelineFtqFault HumaDutMatchDiagVa HumaDutMatchDiagJoint
 HumaDutStqFastTypeRetire HumaDutRobFlags HumaDutOrdinaryEntry HumaDutFaultPage
 HumaDutNpcFetch HumaDutPipelineSv32Load HumaDutPipelineDualWitness HumaDutPipelineConsumer
 HumaDutPipelinePulseLoad HumaDutPipelinePulseRetire HumaDutPipelineLoadWindow
 HumaDutPipelineStable HumaDutPipelineBruBusyWitness.
From Huma Require Import HumaDutPipelineTranslatedBranch HumaDutPipelineTranslatedLoad HumaDutLdEnable.
From Huma Require Import HumaDutPipelineTranslated.
From Huma Require Import HumaDutPipelineIntegerWalk HumaDutPipelineBranchRecords
 HumaDutPipelineBranchTarget HumaDutPipelineStoreExact HumaDutPipelineLoadExact
 HumaDutPipelineLoadWriteExact HumaDutPipelineLoadWrite HumaDutPipelineLoadBoundary
 HumaDutPipelineLoadRecords.
From Huma Require Import HumaDutPipelineOrdinaryExact HumaDutPipelineRegular
 HumaDutPipelineFetchReport HumaDutPipelineSv32Store HumaDutPipelineSv32Load
 HumaDutPipelineBruBusyFault HumaDutKnownMismatch HumaDutPipelineLoadFlushBank
 HumaDutPipelineTrapEvent HumaDutCsrIrq HumaDutLdEnable.
From Huma Require Import HumaDutPipelineRegularReport HumaDutPipelineBranchIndependent
 HumaDutPipelineIntegerBundle HumaDutPipelineConsumer HumaDutPipelineDualWitness
 HumaDutPipelineDirect HumaDutPipelineImpact HumaDutMoveRoute HumaDutPipelineDualChecker
 HumaDutPipelineStoreSplit HumaDutPipelineLoadField HumaDutPipelineRetirement.
From Huma Require Import HumaDutPipelineLoadFieldMapped.
From Huma Require Import HumaDutPipelineLoadFlushValue.
From Huma Require Import HumaDutPipelineFiltered HumaDutPipelineLoadBundle HumaDutPipelineStoreBundle HumaDutPipelineBranchRecords HumaDutIrqExact HumaDutPipelineIrqAdmits.
From Huma Require Import HumaDutPipelineRegularBundle HumaDutPipelineLoadCsr HumaDutPipelineSeipContinuous.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots HumaDutLoadCore HumaDutParcels.
Import Bus LoadLogic.
From Huma Require Import HumaDutEffects HumaDutPriority HumaDutReadTrace HumaDutLoadDecode
  HumaDutLoadFetch HumaDutFetchLine HumaDutCapture HumaDutCapture0 HumaDutSlotsBank0
  HumaDutFence HumaDutWalkTrace HumaDutWalkPorts HumaDutEdgeRetire HumaDutRetire.
Import WalkPorts.
From Huma Require Import HumaDutPipelineLoadFlushPorts HumaDutPipelineWidth HumaDutPipelineWalkContract HumaDutPipelineZicsrWalk HumaDutPipelineWalkReport.
Module PipelineRegularBank.
Import Bus.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis T:LdEnable.trap old=false.
Hypothesis D:PipelineRegular.decode env s j.
Definition ports:=forall n,(17<=n<=70)%nat -> PhysicalEvent.passes st n.
Definition conditions:=PipelineRegularBundle.conditions env s j /\ CsrPathExact.required env s j i.
Lemma parcels n:(n<2)%nat -> PhysicalEvent.passes st n.
Proof.
 intro P. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj1 (PipelineWidth.instruction _ _ _ _ L N E)) as M.
  pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
  assert (Raw : (flag st 206619 = true \/ LoadDecode.accepted st = true) ->
    source st i instruction = LoadFetch.raw st i).
  { intro B. unfold st,i. rewrite (Capture.previous _ _ _ _ _ _ _ L instruction_ff),
      (FetchLine.previous _ _ _ _ _ L I). exact (M B). }
  assert (K : flag st 206619 = true ->
      DutTrace.signal st 362347 1 1 /\ DutTrace.signal st 362349 1 1)
      by exact (fun B => Parcels.compare _ _ _ _ L (Raw (or_introl B))).
    destruct n as [|[|n]]; [| |lia].
    + constructor; [|constructor]. intro G. apply (fun B => proj1 (K B)).
      exact (require _ _ H 362346 0 198 94 334332 197 60 102860 196 21 206623 193 302 206619
        ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
        ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G).
    + constructor; [|constructor]. intro G. apply (fun B => proj2 (K B)).
      exact (require _ _ H 362348 2 198 95 334330 197 61 102882 196 21 206623 193 302 206619
        ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
        ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G).
Qed.
Section Active.
Hypothesis A:CsrIrq.arbitration old st.
Let I:=proj1 (IrqExact.presence_iff _ _ _ _ _ L E) (proj1 A).
Let P:=proj1 (proj2 (PipelineTrapEvent.arbitration _ _ _ _ L E) A).
Lemma common (F:word old 89879=0):NormalBank.common old st i (Sequential.fetch env s j i).
Proof.
 destruct D as [K|[K|[K|K]]].
 - pose proof (proj1 (PipelineFetchReport.integer25 _ _ _ _ L E N F I K) P) as U.
   exact (Arithmetic.common _ _ _ _ L E (PipelineArithmetic.normal_clear _ _ _ _ L N E
     (conj (PipelineFetchReport.integer_clear _ _ _ _ L E N F I K U) K))).
 - destruct (proj1 (PipelineBruBusyFault.port _ _ _ _ L E N0 F I K) P) as [Ft Al].
   exact (proj1 (PipelineTranslatedBranch.facts _ _ _ _ L E N0 F I K Ft Al)).
 - exact (PipelineStoreChecker.common _ _ _ _ L E N0 F I K
    (proj1 (PipelineSv32Store.store25 _ _ _ _ L E N F I K) P)).
 - exact (PipelineLoadCsr.common _ _ _ _ L E N F I K
    (proj1 (PipelineSv32Load.load25 _ _ _ _ L E N F I K) P)).
Qed.
Lemma fences n:(12<=n<=16)%nat -> PhysicalEvent.passes st n.
Proof.
 intro B. destruct (Z.eq_dec (word old 89879) 0) as [F|F].
 - exact (NormalBank.fences _ _ _ _ L E (common F) n B).
 - pose proof (proj2 (PipelineRegular.classify _ _ _ _ L E N0 T D F)) as K.
   exact (FenceTrace.check _ _ _ _ L (PipelineLoadFlushPorts.fence _ _ _ _ L E N K) n B).
Qed.
Lemma walk:(forall n,(2<=n<=11)%nat -> PhysicalEvent.passes st n) <-> PipelineWalkReport.report env s j.
Proof.
 pose proof (proj1 (proj1 (orb_false_iff _ _) T)) as U.
 exact (iff_trans (PipelineWalkContract.iff_ports _ _ _ _ L (proj2 (EdgeRetire.active_iff _ _ _ _ L) E))
   (iff_trans (PipelineZicsrWalk.bridge _ _ _ _ L E A U)
    (PipelineWalkReport.exact _ _ _ _ L E N A U))).
Qed.
Theorem bank n:(27<=n<=61)%nat ->
 (PhysicalEvent.passes st n <-> (n=37%nat \/ n=51%nat -> CsrPathExact.required env s j i)).
Proof.
 intro R. destruct (Z.eq_dec (word old 89879) 0) as [F|F].
 - exact (PipelinePassive.exact_bank _ _ _ _ L E (common F) n ltac:(lia)).
 - destruct (PipelineRegular.classify _ _ _ _ L E N0 T D F) as [G K].
   exact (PipelineLoadFlushBank.bank _ _ _ _ L E N T A K G F n ltac:(lia)).
Qed.
Theorem continuous:(RobSpan.count old=S i -> PipelineSeipContinuous.held env j) ->
 forall n,(27<=n<=61)%nat -> PhysicalEvent.passes st n.
Proof.
 intros H n R. apply (proj2 (bank n R)). intros _ U.
 exact (PipelineSeipContinuous.stable _ _ _ _ L E (H U)).
Qed.
End Active.
Theorem exact:ports <-> conditions.
Proof.
 pose proof (PipelineRegularBundle.exact _ _ _ _ L E N0 T D) as Y.
 split.
 - intro U. assert (B:PipelineRegularBundle.ports s j) by (intros n R;apply U;lia).
   pose proof (proj1 Y B) as C. split;[exact C|].
   exact (proj1 (bank (proj1 C) 37%nat ltac:(lia)) (U 37%nat ltac:(lia)) (or_introl eq_refl)).
 - intros [C H] n R. destruct (le_dec 27 n);[destruct (le_dec n 61)|].
   + exact (proj2 (bank (proj1 C) n ltac:(lia)) (fun _=>H)).
   + exact (proj2 Y C n ltac:(lia)).
   + exact (proj2 Y C n ltac:(lia)).
Qed.
Theorem checker : PhysicalChecker.checked st <-> conditions /\ PipelineWalkReport.report env s j.
Proof.
 split.
 - intro C. assert (B:conditions).
   { apply (proj1 exact). intros n R. exact (PipelineStable.checker_port _ n C ltac:(lia)). }
   split;[exact B|]. apply (proj1 (walk (proj1 (proj1 B)))). intros n R. exact (PipelineStable.checker_port _ n C ltac:(lia)).
 - intros [B W]. pose proof (proj1 (proj1 B)) as A.
   apply PhysicalChecker.collect. intros n R.
   destruct (lt_dec n 2);[apply parcels;lia|].
   destruct (lt_dec n 12);[exact (proj2 (walk A) W n ltac:(lia))|].
   destruct (lt_dec n 17);[apply (fences A);lia|].
   exact (proj2 exact B n ltac:(lia)).
Qed.
End Trace.
End PipelineRegularBank.
