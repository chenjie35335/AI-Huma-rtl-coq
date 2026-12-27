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
From Huma Require Import HumaDutNpcDeepStaTlbBusyEffective HumaDutNpcDeepStaTlbRsNames
 HumaDutNpcDeepStaTlbPrfMux HumaDutMatchPath HumaDutAddMove HumaDutStqDataVersion HumaDutStq.
Module NpcDeepStaTlbBusyStore.
Import Bus NpcDeepStaTlbStore StqFastTypeQBPayload StqFastTypeQBPayloadAge NpcDeepStaTlbRetire NpcDeepStaTlbOperand.
Definition inputs env s j i:=
 forall a b,span env s j i a b ->
 forall m p,last (sta env s j i) a j m p -> StqStaStage.member_port p ->
 trigger env s m p -> links s j i m p ->
 forall k n,(S m<=k<j)%nat -> selected env s j i k n ->
 (let v:=AddMove.version (fst(s j)) j i (GprOriginMatch.insn (GprOrigin.source s j i)) in
  0<snd v<128 -> NpcDeepStaTlbBusyEffective.inputs env s (Nat.pred a) (snd v) m) /\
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
Theorem reduce : StqFastTypeQNoA.rv32im s (S j) ->
 PipelineStoreReport.safe env s j -> inputs env s j i -> NpcDeepStaTlbBase.inputs env s j i.
Proof.
 intros N0 S0 D a b B m p M P T X k n R Y.
 destruct (D a b B m p M P T X k n R Y) as [G Z].
 assert (N:StqFastTypeQNoA.rv32im s j) by (intros z w W; apply N0;lia).
 split;[right|exact Z]. intros l H.
 refine (NpcDeepStaTlbRsIssue.base _ _ _ _ L E F I K a b m l N S0 B ltac:(lia) H _).
 destruct H as (Port&_&_&_&t&J&Route&Kind). subst a.
 pose proof Route as [r [_ [_ W]]].
 pose proof (proj1 (StqFastTypeQBWidthHistory.earlier _ _ _ _ _ _ W)) as Q.
 pose proof (StqFastTypeQBPaidResident.location _ _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) (proj1 B)) as O.
 assert (A:WbRobNonzero.allocated_lane s j (RobPhysical.index old i) t b).
 { exact (conj (conj (proj1 (proj1 O)) (conj (proj1 (proj2 (proj1 B))) (proj2 (proj2 (proj1 O))))) (proj2 O)). }
 pose proof (proj1 (NpcDeepStaTlbRsIssue.name _ _ _ _ L E t b m l N B ltac:(lia) Port Route Kind)) as Name.
 pose proof (proj1 (NpcDeepStaTlbRsNames.value _ _ _ _ _ _ _
  (MatchPath.earlier _ _ _ _ m (DutEdge.previous _ _ _ _ L) ltac:(lia))
  (proj1 (proj1 (proj2 O))) Port Route Kind)) as Tag.
 intro V. specialize (G V).
 set (v:=AddMove.version old j i x).
 change (0<snd v<128) in V. change (NpcDeepStaTlbBusyEffective.inputs env s t (snd v) m) in G.
 change (NpcDeepStaTlbPrfMux.index (fst(s m)) l=snd v) in Name.
 assert (Y0:word (fst(s(S t))) (HumaDutCsrPathIqRs1.CsrPathIqRs1.ren b)=snd v) by exact (eq_trans (eq_sym Tag) Name).
 unfold v,AddMove.version in V,G,Y0 |- *. fold old i x.
 destruct (bitSlice x 15 20=?0) eqn:C;[cbn in V;lia|]. apply Z.eqb_neq in C.
 pose proof (bitSlice_bounds 15 20 x) as D0. change (0<=bitSlice x 15 20<32) in D0.
 exact (NpcDeepStaTlbBusyEffective.read init env s j i t b m (bitSlice x 15 20) l x L E
   (proj1 (Slots.on_trace _ _ _ _ L)) (StqFastTypeQNoA.plain _ _ _ _ L N0)
   A ltac:(lia) eq_refl Port Route Kind ltac:(lia) V Y0 G).
Qed.
Theorem passes : StqFastTypeQNoA.rv32im s (S j) ->
 PipelineStoreReport.safe env s j -> inputs env s j i -> PhysicalEvent.passes st 21.
Proof.
 intros N S0 Y. exact (NpcDeepStaTlbBase.passes _ _ _ _ L E F I K ltac:(intros z w W;apply N;lia) S0 (reduce N S0 Y)).
Qed.
Theorem priority : StqFastTypeQNoA.rv32im s (S j) ->
 (PipelineStoreReport.safe env s j -> inputs env s j i) ->
 (PipelineStoreReport.safe env s j -> bitSlice x 20 25<>0 -> PipelineStoreStall.inputs env s j i x) ->
 (PipelineStoreReport.ports s j /\ PipelineStoreReport.lanes env s j <-> PipelineStoreReport.safe env s j).
Proof.
 intros N R T. 
 exact (NpcDeepStaTlbBase.priority _ _ _ _ L E F I K N (fun S0=>reduce N S0 (R S0)) T).
Qed.
End Store.
End NpcDeepStaTlbBusyStore.
