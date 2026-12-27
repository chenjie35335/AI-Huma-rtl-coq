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
From Huma Require Import HumaDutPipelineStoreWinner HumaDutPipelineStoreRound
 HumaDutPipelineWakeFind HumaDutPipelineWriteStall HumaDutNpcDeepStaTlbBusyStore.
From Huma Require Import HumaDutNpcDeepStaTlbClosed HumaDutPipelineStorePorts.
From Huma Require Import HumaDutPipelineLoadConsensus HumaDutPipelineStore HumaDutPipelineWakeStore
 HumaDutNpcDeepStaTlbBase HumaDutStateNextLocal HumaDutStqDataTag.
Module PipelineStoreBoth.
Import PipelineWakeFind.
Definition pending env s t v k:=forall p n u,(p<k /\ u<18)%nat ->
 pulse s t v p n u -> (17<=stamp p u)%nat ->
 (PipelineStoreWinner.clear env s (stamp p u) n \/ PipelineLoadConsensus.agrees (fst(s(stamp p u))) n).
Lemma early env s p n:(p<17)%nat -> PipelineStoreWinner.clear env s p n.
Proof.
 intros T j q J Q V I B O R [(i&l&k&r&W&_&_&D)|[_ [P _]]];[|lia].
 specialize (D ltac:(lia)). destruct D as [[_ U] _].
 destruct W as (_&_&_&[[A _] _]&_). lia.
Qed.
Import Bus NpcDeepStaTlbStore StqFastTypeQBPayload StqFastTypeQBPayloadAge NpcDeepStaTlbRetire NpcDeepStaTlbOperand.
Definition inputs env s j i:=
 forall a b,span env s j i a b ->
 forall m p,last (sta env s j i) a j m p -> StqStaStage.member_port p ->
 trigger env s m p -> links s j i m p ->
 forall k n,(S m<=k<j)%nat -> selected env s j i k n ->
 (let v:=AddMove.version (fst(s j)) j i (GprOriginMatch.insn (GprOrigin.source s j i)) in
  0<snd v<128 -> pending env s (Nat.pred a) (snd v) m).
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
Lemma resolve : StqFastTypeQNoA.rv32im s (S j) ->
 forall p n,(p<=S j)%nat -> ((17<=p)%nat ->
   PipelineStoreWinner.clear env s p n \/ PipelineLoadConsensus.agrees (fst(s p)) n) ->
 NpcDeepStaTlbBusyEffective.allowed env s p n.
Proof.
 intros N p n P D. pose proof (StqFastTypeQNoA.plain _ _ _ _ L N) as A.
 assert (C:PipelineStoreWinner.clear env s p n \/ PipelineLoadConsensus.agrees (fst(s p)) n).
 { destruct (le_dec 17 p);[apply D|left;apply early];lia. }
 destruct C as [C|C];[left|right;exact C].
 apply (PipelineStoreRound.refine_write _ _ _ _ _ _ L A P).
 apply (PipelineStoreWinner.refine_write _ _ _ _ _ _ L A P).
 exact C.
Qed.
Theorem reduce : StqFastTypeQNoA.rv32im s (S j) -> inputs env s j i ->
 NpcDeepStaTlbBusyStore.inputs env s j i.
Proof.
 intros N D a b B m p M P T X k n R Y. pose proof (D a b B m p M P T X k n R Y) as G.
 assert (A:StqFastTypeQNoA.rv32im s j) by (intros t h H;apply N;lia).
 pose proof (proj2 (PipelineStorePorts.decoded _ _ _ _ L E A F I K)) as Ty.
 pose proof (DutEdge.previous _ _ _ _ L) as J.
 split;[|exact (NpcDeepStaTlbClosed.translated _ _ _ _ _ _ _ _ _ _ _ L E (StqFastTypeQNoA.plain _ _ _ _ J A) Ty B M R Y)].
 intros v V u e l U W.
 apply (resolve N);[unfold stamp;destruct (l<?4)%nat;lia|exact (G V u e l U W)].
Qed.
Definition data:=let v:=StqDataVersion.rs2 old j i x in
 snd v<>0 -> forall t b,span env s j i (S t) b ->
 forall k l,last (std s j i) (S t) j k l -> pending env s t (snd v) k.
Theorem priority : StqFastTypeQNoA.rv32im s (S j) ->
 (PipelineStoreReport.safe env s j -> inputs env s j i) ->
 (PipelineStoreReport.safe env s j -> bitSlice x 20 25<>0 -> data) ->
 (PipelineStoreReport.ports s j /\ PipelineStoreReport.lanes env s j <-> PipelineStoreReport.safe env s j).
Proof.
 intros N0 R D. pose proof (DutEdge.previous _ _ _ _ L) as J.
 assert (A:StqFastTypeQNoA.rv32im s j) by (intros z w Z;apply N0;lia).
 apply (PipelineStoreReport.priority _ _ _ _ L E A F I K).
 - intro S0. exact (NpcDeepStaTlbRetire.address _ _ _ _ L K E F I A S0
    (NpcDeepStaTlbOperand.reduce _ _ _ _ _ J (StqFastTypeQNoA.plain _ _ _ _ J A)
     (NpcDeepStaTlbBase.reduce _ _ _ _ L E F I K A S0
      (NpcDeepStaTlbBusyStore.reduce _ _ _ _ L E F I K N0 S0 (reduce N0 (R S0)))))).
 - intro G. destruct (Z.eq_dec (bitSlice x 20 25) 0) as [Z|Z];[left;exact Z|].
   right. left;right;right;right. unfold PipelineWakeStore.inputs. cbv zeta.
   intros NZ. pose proof (StqFastTypeQNoA.plain _ _ _ _ L N0) as N. split;[exact N|].
 intros t b B k l V p n u P Y.
 pose proof (proj1 V) as Time.
 assert (Power:DutTrace.signal (env (S p)) reset_n_id 1 1).
 { destruct (lt_dec p t) as [Q|Q].
   - destruct Y as (_&_&_&_&_&Own).
     exact (StateNextLocal.nonzero_running _ _ _ _ _ (StqDataTag.prefix _ _ _ _ (S(S p)) L ltac:(lia))
      (proj1 (proj1 (Own (S(S p)) ltac:(lia))))).
   - exact (proj1 (proj1 (proj2 (proj1 (proj1 B))) (S p) ltac:(lia))). }
 destruct (PipelineWakeFind.selected init env s (S j) t _ p n u L N ltac:(lia) Power (proj2 P) Y)
   as [T [_ [z M]]].
 apply (NpcDeepStaTlbBusyEffective.permit init env s (S j) (stamp p u) n _ z L N ltac:(lia) M).
 apply (resolve N0);[lia|exact (D G Z NZ t b B k l V p n u P Y)].
Qed.
End Store.
End PipelineStoreBoth.


