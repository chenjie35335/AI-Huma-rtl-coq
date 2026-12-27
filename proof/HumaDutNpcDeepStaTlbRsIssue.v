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
From Huma Require Import HumaDutNpcDeepStaTlbRsNames HumaDutNpcDeepStaTlbRsIndex HumaDutNpcDeepStaTlbRsReference
 HumaDutNpcDeepStaTlbPrfMux HumaDutStqFastTypeQBPaidResident HumaDutRobDonePhysical HumaDutWbRobNonzero
 HumaDutStqFastTypeQBWidthOrigin HumaDutPipelineOperandGrant HumaDutPipelineRegisterVersion HumaDutMatchPath
 HumaDutStqDataVersion HumaDutAddMove HumaDutNpcDeepLdIqNetworks HumaDutStqWrite HumaDutCsrPathIqOperandMap.
Module NpcDeepStaTlbRsIssue.
Import Bus StqFastTypeQBPayload NpcDeepStaTlbOperand.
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
Lemma name t b m p :
 StqFastTypeQNoA.rv32im s j ->
 span env s j i (S t) b -> (m<j)%nat -> StqStaStage.member_port p ->
 StqFastTypeQBWidthHistory.routed env s m p t b -> StqFastTypeQOrigin.kind (fst(s(S t))) b=6 ->
 NpcDeepStaTlbPrfMux.index (fst(s m)) p=snd (AddMove.version old j i x) /\
 NpcDeepStaTlbPrfMux.enable (fst(s m)) p=1.
Proof.
 intros N B M P R D. pose proof (DutEdge.previous _ _ _ _ L) as Lj.
 pose proof (StqFastTypeQBPaidResident.location _ _ _ _ _ _ _ Lj (proj1 B)) as O.
 assert (A:WbRobNonzero.allocated_lane s j (RobPhysical.index (fst(s j)) i) t b).
 { exact (conj (conj (proj1 (proj1 O)) (conj (proj1 (proj2 (proj1 B))) (proj2 (proj2 (proj1 O))))) (proj2 O)). }
 pose proof (proj1 (proj1 A)) as J.
 pose proof (MatchPath.earlier _ _ _ _ (S t) Lj ltac:(lia)) as T.
 destruct (NpcDeepStaTlbRsIndex.address _ _ _ _ _ T (proj1 (proj2 O)) D) as (r&u&W&Y).
 destruct (NpcDeepStaTlbRsNames.value _ _ _ _ _ _ _ (MatchPath.earlier _ _ _ _ m Lj ltac:(lia)) (proj1 (proj1 (proj2 O))) P R D) as [Q G].
 split;[|exact G]. refine (eq_trans Q (eq_trans Y _)).
 unfold x. rewrite (StqFastTypeQBWidthOrigin.packet _ _ _ _ _ _ _ Lj B).
 exact (PipelineRegisterVersion.named _ _ _ _ _ _ _ _ _ _ false L E N A W).
Qed.
Theorem base a b m p :
 StqFastTypeQNoA.rv32im s j -> PipelineStoreReport.safe env s j ->
 span env s j i a b -> (m<j)%nat -> issued env s j i a b m p ->
 PipelineOperandGrant.available s j i m x ->
 StqStaReg.sent (fst(s m)) p StqStaReg.base=SeqCompare.a st.
Proof.
 intros N S0 B M (P&_&_&_&t&Y&R&D) Read. subst a.
 destruct (name t b m p N B M P R D) as [A G].
 pose proof (NpcDeepStaTlbRsReference.base _ _ _ _ L E N F I K S0) as Eq. fold st old i x in Eq. rewrite Eq.
 rewrite (NpcDeepStaTlbPrfMux.source _ _ _ _ _ (MatchPath.earlier _ _ _ _ m (DutEdge.previous _ _ _ _ L) ltac:(lia)) P).
 unfold NpcDeepStaTlbPrfMux.value_of. rewrite G,A.
 assert (V:0<=NpcDeepStaTlbPrfMux.index (fst(s m)) p<128) by (exact (bitSlice_bounds 151 158 _)).
 rewrite A in V. destruct (snd (AddMove.version old j i x)=?0) eqn:Z.
 - unfold StqDataVersion.fetch. rewrite Z. reflexivity.
 - apply Z.eqb_neq in Z. exact (Read ltac:(fold old;lia)).
Qed.
End Store.
End NpcDeepStaTlbRsIssue.
