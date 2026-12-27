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
From Huma Require Import HumaDutPipelineStoreBoth HumaDutNpcDeepLdFlush
 HumaDutStqStaMode HumaDutPipelineEpochMixed HumaDutWbRobRetained.
From Huma Require Import HumaDutPipelineStoreCollision.
From Huma Require Import HumaDutPipelineStoreResidency.
From Huma Require Import HumaDutPipelineLoadConsensus.
Module PipelineStoreWindow.
Import PipelineWakeFind Bus StqFastTypeQBPayloadAge.
Definition recycled (s:nat->IFF) q p:=exists u,(8<=u /\ u+9<=p)%nat /\ NpcDeepLdFlush.killed (fst(s u)) q=true.
Lemma cause init env s h p j q :
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> 0<=q<64 ->
 p=S(S j) -> (p<=h)%nat -> PipelineStoreWinner.mixed env s q j ->
 (52<=p)%nat \/ recycled s q p.
Proof.
 intros L N Q J T (i&l&k&r&W&_&_&D).
 destruct (le_dec 52 p) as [A|A];[now left|right].
 destruct (D ltac:(lia)) as ([K R]&_&t&U&_&[[B G]|[(u&V&C&_&_&(a&f&b&[A0 _]&_&A1&_)&F) Y]]).
 - destruct W as ((I&_&_&M&_)&[_ [X _]]&_&[[Z _] [Y _]]&_).
   pose proof (PipelineStoreRound.separated init env s h q k r i l L N Q ltac:(lia) X Y). lia.
 - destruct W as (_&_&_&[[Z _] _]&_). exists u. split;[lia|exact C].
Qed.
Definition early_window (s:nat->IFF) j:= (j<=54)%nat /\ forall q u,0<=q<64 ->
 (8<=u /\ u+12<=j)%nat -> NpcDeepLdFlush.killed (fst(s u)) q=false.
Definition uniform (s:nat->IFF) j:=forall p n,(17<=p /\ p+3<=j)%nat ->
 PipelineLoadConsensus.agrees (fst(s p)) n.
Definition quiet s j:=PipelineStoreResidency.protected s j \/ uniform s j.
Lemma previous s j:early_window s j \/ PipelineStoreCollision.isolated s j -> quiet s j.
Proof.
 intros [[_ W]|X];left;[exact (PipelineStoreResidency.no_kill _ _ W)|].
 intros q u r Q T C (i&B&_&a&l&J&H) _.
 apply (X q u r Q ltac:(lia) C). exists a,l. split;[lia|exact H].
Qed.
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
Lemma both t v k : StqFastTypeQNoA.rv32im s (S j) -> quiet s j -> (S k<j)%nat ->
 PipelineStoreBoth.pending env s t v k.
Proof.
 intros N Window K0 p n u P W T.
 destruct Window as [Window|U].
 2:{ right. apply U. split;[exact T|]. unfold stamp. destruct (u<?4)%nat;lia. }
 left. apply (PipelineStoreResidency.clear _ _ _ _ _ _ L
   (StqFastTypeQNoA.plain _ _ _ _ L N) Window).
 unfold stamp. destruct (u<?4)%nat;lia.
Qed.
Theorem all_modes : StqFastTypeQNoA.rv32im s (S j) ->
 (quiet s j \/ (bitSlice x 15 20=0 /\ bitSlice x 20 25=0)) ->
 (PipelineStoreReport.ports s j /\ PipelineStoreReport.lanes env s j <-> PipelineStoreReport.safe env s j).
Proof.
 intros N Cases. apply (PipelineStoreBoth.priority _ _ _ _ L E F I K N).
 - intros G a b B m p M P T X k n R Y v V. destruct Cases as [C|[Z _]].
     * apply (both _ _ _ N C). exact (proj2 (proj1 M)).
     * unfold v,AddMove.version in V. fold old i x in V. rewrite Z,Z.eqb_refl in V. cbn in V. lia.
 - intros G NZ. destruct Cases as [C|[_ Z]];[|contradiction].
   unfold PipelineStoreBoth.data. cbv zeta. intros R t b B k l M.
   apply (both _ _ _ N C). exact (proj2 (proj1 M)).
Qed.
Corollary first_cycles_all : StqFastTypeQNoA.rv32im s (S j) ->
 (j<20)%nat -> PipelineStoreReport.safe env s j ->
 PipelineStoreReport.ports s j /\ PipelineStoreReport.lanes env s j.
Proof.
 intros N T. refine (proj2 (all_modes N (or_introl _))).
 left. apply PipelineStoreResidency.no_kill. intros;lia.
Qed.
Corollary zero_all : StqFastTypeQNoA.rv32im s (S j) ->
 bitSlice x 15 20=0 -> bitSlice x 20 25=0 -> PipelineStoreReport.safe env s j ->
 PipelineStoreReport.ports s j /\ PipelineStoreReport.lanes env s j.
Proof. intros N A B. exact (proj2 (all_modes N (or_intror (conj A B)))). Qed.
Theorem direct : StqFastTypeQNoA.rv32im s (S j) -> StqStaMode.direct old=true ->
 (quiet s j \/ (bitSlice x 15 20=0 /\ bitSlice x 20 25=0)) ->
 (PipelineStoreReport.ports s j /\ PipelineStoreReport.lanes env s j <-> PipelineStoreReport.safe env s j).
Proof. intros N _ C. exact (all_modes N C). Qed.
Corollary first_cycles : StqFastTypeQNoA.rv32im s (S j) -> StqStaMode.direct old=true ->
 (j<20)%nat -> PipelineStoreReport.safe env s j ->
 PipelineStoreReport.ports s j /\ PipelineStoreReport.lanes env s j.
Proof.
 intros N D T. refine (proj2 (direct N D (or_introl _))).
 left. apply PipelineStoreResidency.no_kill. intros;lia.
Qed.
Corollary zero : StqFastTypeQNoA.rv32im s (S j) -> StqStaMode.direct old=true ->
 bitSlice x 15 20=0 -> bitSlice x 20 25=0 -> PipelineStoreReport.safe env s j ->
 PipelineStoreReport.ports s j /\ PipelineStoreReport.lanes env s j.
Proof. intros N D A B. exact (proj2 (direct N D (or_intror (conj A B)))). Qed.
End Store.
End PipelineStoreWindow.


