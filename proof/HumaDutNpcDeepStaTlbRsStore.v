From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutEdge HumaDutStqStaMode HumaDutStqProtocol HumaDutLoadHistory
 HumaDutGprOrigin HumaDutGprOriginMatch HumaDutSlots HumaDutStqStaStage
 HumaDutPipelineStoreReport HumaDutPipelineSv32Store HumaDutStqFastTypeQBPayload HumaDutStqFastTypeQBPayloadAge
 HumaDutNpcDeepStaTlbMap HumaDutNpcDeepStaTlbStore HumaDutNpcDeepStaTlbRecord
 HumaDutNpcDeepStaTlbWitness HumaDutNpcDeepStaTlbLookup HumaDutNpcDeepStaTlbStable HumaDutNpcDeepStaTlbLane
 HumaDutPriority HumaDutStqFastTypeQNoA HumaDutIrqWinner HumaDutPipelineAddress
 HumaDutPipelineStoreStall HumaDutStqStaWitness HumaDutCsrEvent.
Import NpcDeepStaTlbLane.
From Huma Require Import HumaDutNpcDeepStaTlbRetire HumaDutNpcDeepStaTlbVaddr HumaDutNpcDeepStaTlbDispatchVA
 HumaDutStqFastTypeQBWidthHistory HumaDutStqFastTypeQOrigin HumaDutStqStaRequest HumaDutStqStaFields
 HumaDutStqStaReg HumaDutStqStaReference HumaDutSeqCompare HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutNpcDeepStaTlbOperand HumaDutNpcDeepStaTlbDispRetire.
From Huma Require Import HumaDutNpcDeepStaTlbBase HumaDutNpcDeepStaTlbRsIssue HumaDutPipelineWakeSource
 HumaDutStqFastTypeQBPaidResident HumaDutWbRobNonzero HumaDutRobDonePhysical.
Module NpcDeepStaTlbRsStore.
Import Bus NpcDeepStaTlbStore StqFastTypeQBPayload StqFastTypeQBPayloadAge NpcDeepStaTlbRetire NpcDeepStaTlbOperand.
Definition inputs env s j i:=
 forall a b,span env s j i a b ->
 forall m p,last (sta env s j i) a j m p -> StqStaStage.member_port p ->
 trigger env s m p -> links s j i m p ->
 forall k n,(S m<=k<j)%nat -> selected env s j i k n ->
 (witness env s j k n \/ PipelineWakeSource.ready s j i (Nat.pred a) m (GprOriginMatch.insn (GprOrigin.source s j i)) false) /\
 NpcDeepStaTlbRetire.translated s j i k n.
Section Store.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis K:StqProtocol.stores (LoadHistory.key x)=true.
Theorem reduce : StqFastTypeQNoA.rv32im s j ->
 PipelineStoreReport.safe env s j -> inputs env s j i -> NpcDeepStaTlbBase.inputs env s j i.
Proof.
 intros N S0 D a b B m p M P T X k n R Y.
 destruct (D a b B m p M P T X k n R Y) as [[W|G] Z];[exact (conj (or_introl W) Z)|].
 split;[right|exact Z]. intros l H.
 refine (NpcDeepStaTlbRsIssue.base _ _ _ _ L E F I K a b m l N S0 B ltac:(lia) H _).
 destruct H as (_&_&_&_&t&J&[r [_ [_ W]]]&_). subst a.
 pose proof (proj1 (StqFastTypeQBWidthHistory.earlier _ _ _ _ _ _ W)) as Q.
 pose proof (StqFastTypeQBPaidResident.location _ _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) (proj1 B)) as O.
 assert (A:WbRobNonzero.allocated_lane s j (RobPhysical.index old i) t b).
 { exact (conj (conj (proj1 (proj1 O)) (conj (proj1 (proj2 (proj1 B))) (proj2 (proj2 (proj1 O))))) (proj2 O)). }
 exact (PipelineWakeSource.read init env s j i t b m x false L E A ltac:(lia) G).
Qed.
Theorem passes : StqFastTypeQNoA.rv32im s j ->
 PipelineStoreReport.safe env s j -> inputs env s j i -> PhysicalEvent.passes st 21.
Proof.
 intros N S0 Y. exact (NpcDeepStaTlbBase.passes _ _ _ _ L E F I K N S0 (reduce N S0 Y)).
Qed.
Theorem priority : StqFastTypeQNoA.rv32im s (S j) ->
 (PipelineStoreReport.safe env s j -> inputs env s j i) ->
 (PipelineStoreReport.safe env s j -> bitSlice x 20 25<>0 -> PipelineStoreStall.inputs env s j i x) ->
 (PipelineStoreReport.ports s j /\ PipelineStoreReport.lanes env s j <-> PipelineStoreReport.safe env s j).
Proof.
 intros N R T. pose proof (DutEdge.previous _ _ _ _ L) as J.
 assert (A:StqFastTypeQNoA.rv32im s j) by (intros z w Z; apply N;lia).
 exact (NpcDeepStaTlbBase.priority _ _ _ _ L E F I K N (fun S0=>reduce A S0 (R S0)) T).
Qed.
End Store.
End NpcDeepStaTlbRsStore.
