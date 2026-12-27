From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots.
Import Frame Bus.
From Huma Require Import HumaDutPriority HumaDutEdge HumaDutEdgeRetire.

From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutLoadDecode.
From Huma Require Import HumaDutFaultData HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutIrqWinner HumaDutOrdinaryEntry HumaDutPipelineWidth HumaDutGprOrigin
 HumaDutGprOriginMatch HumaDutStqFastTypeQNoA.
From Huma Require Import HumaDutPipelineStore.
From Huma Require Import HumaDutPipelineFetchReport HumaDutPipelineStorePorts
 HumaDutPipelineStoreMasks HumaDutStqWrite HumaDutPipelineAddress HumaDutPipelineStore
 HumaDutStqFastTypeQBSingleChecker.

From Huma Require Import HumaDutStqTrace HumaDutStqHistory HumaDutStqStaHistory HumaDutStqStaResult
 HumaDutStqStaWitness HumaDutStqFastTypeQBFPacket HumaDutFrontRetired HumaDutMatchReplay
 HumaDutLoadAddress HumaDutStqFastPayload HumaDutStoreDecode HumaDutStqFastOutputs HumaDutEdgeRetire
 HumaDutStoreLanes HumaStore.
From Huma Require Import HumaDutStqFastTypeQBHeldChecker HumaDutStoreDecodeData HumaDutMemStep HumaDutStqWrite.
From Huma Require Import HumaDutPipelineStoreStrobe HumaDutPipelineStoreReport
 HumaDutPipelineStoreExact HumaDutPipelineStoreChecker HumaDutPipelineOrdinaryExact
 HumaDutPipelineSv32Store HumaDutPipelineClosure HumaDutChecker.
From Huma Require Import HumaDutPipelineStoreLanes HumaDutPipelinePulseStore
 HumaDutPipelinePulseEvidence HumaDutPipelineStoreControl HumaDutPipelineRegular
 HumaDutPipelineIrqAdmits HumaDutPipelineTrapEvent HumaDutIrqExact HumaDutCsrIrq HumaDutLdEnable.
From Huma Require Import HumaDutPipelineStoreBundle HumaDutPipelineStoreSplit.
From Huma Require Import HumaDutPipelineStorePhysical HumaDutPipelineDataEffective
 HumaDutStqStaReference HumaDutStqDataVersion HumaDutPipelineWidth HumaDutPipelineStoreMasks
 HumaDutPipelineFetchReport HumaDutPipelineSv32Store HumaDutReadRoute HumaDutLoadDecode
 HumaDutCapture HumaDutCapture0 HumaDutReadTrace HumaDutRs2 HumaDutNoWrite HumaDutSequential HumaDutFetchLine HumaDutLoadFetch.
Module PipelineStoreBefore.
Import StqProtocol.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis K:StqProtocol.stores (LoadHistory.key x)=true.


Let Act:=proj2 (EdgeRetire.active_iff _ _ _ _ L) E.
Let q:=StqTrace.qid old i.
Definition pa:=PipelineStorePhysical.compose old i (PipelineDataEffective.address env s j).
Definition operand:=StqDataVersion.fetch s (StqDataVersion.rs2 old j i x).
Definition width:=bits (LoadHistory.key x).
Definition conditions:=
 (PipelineStoreSplit.sta_hit env s j -> StqTrace.pa old q=pa) /\
 (PipelineStoreSplit.std_hit env s j -> StqTrace.operand old q mod 2^width=operand mod 2^width).
Lemma fields:PipelineStoreReport.safe env s j ->
 LoadAddress.address st=pa /\ StoreDecode.size st=width /\ StoreDecodeData.rs2 st=operand.
Proof.
 intro Safe. destruct (proj1 (PipelineFetchReport.store25 _ _ _ _ L E N F I K)
    (proj2 (PipelineSv32Store.store25 _ _ _ _ L E N F I K) Safe)) as (V&B&D).
 pose proof (PipelineStoreMasks.accepted _ _ _ _ L E N F I K V B D) as Fire.
 destruct (StqProtocol.fetch _ _ _ _ L Act) as [On Size].
 specialize (Size Fire). pose proof (eq_trans On Fire) as En. fold st i in En,Size.
 unfold StoreDecode.enabled,LoadDecode.writing in En. pose proof (proj1 (andb_true_iff _ _) En) as R.
 destruct (proj1 (andb_true_iff _ _) (proj1 R)) as [Acc Store].
 split.
 - destruct (Frame.at_edge _ _ _ _ L) as [d H].
   pose proof (ReadRoute.bit_value _ _ _ _ (proj1 (LoadDecode.decode_paths d st H Act))) as Z.
   unfold LoadDecode.memory in Z. rewrite Acc,Store in Z.
   unfold pa,st. rewrite (PipelineStorePhysical.address _ _ _ _ L E N F I K Safe),
    <-(PipelineDataEffective.memory _ _ _ _ L E N Z).
   now rewrite (StqStaReference.effective d _ H Act Acc Store).
 - split.
   + unfold raw_key,st,i in Size. rewrite (PipelineStoreMasks.raw _ _ _ _ L E N) in Size. exact Size.
   + destruct (PipelineWidth.instruction _ _ _ _ L N E) as [M X].
     pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as J.
     assert (A:ReadTrace.matching st i).
     { intros _ B0. unfold st,i. rewrite (Capture.previous _ _ _ _ _ _ _ L instruction_ff),
       (FetchLine.previous _ _ _ _ _ L J). exact (M (or_intror B0)). }
     assert (Y:NoWrite.insn old i=x).
     { fold i x in X. rewrite X. exact (eq_trans (M (or_intror Acc)) (Sequential.instruction _ _ _ _ i (DutEdge.previous _ _ _ _ L) J)). }
     transitivity (MemStep.operand st i (NoWrite.insn old i)).
     * exact (eq_trans (Rs2.on_trace _ _ _ _ L Act A En) (MemStep.source_value _ _ _ _ L)).
     * rewrite Y. unfold MemStep.operand,operand,StqDataVersion.rs2;cbv zeta.
       destruct (bitSlice x 20 25 =? 0) eqn:U;[reflexivity|].
       apply (StqDataVersion.at_slot _ _ _ _ _ _ L (proj1 (proj2 E)) J).
       apply Z.eqb_neq in U. assert (0<=bitSlice x 20 25<32) by exact (bitSlice_bounds 20 25 x). lia.
Qed.
Theorem exact:PipelineStoreReport.safe env s j ->
 (PipelineStoreSplit.conditions env s j <-> conditions).
Proof.
 intro S0. destruct (fields S0) as (A&W&D).
 unfold PipelineStoreSplit.conditions,PipelineStoreSplit.address,PipelineStoreSplit.data,conditions.
 fold st. rewrite A,W,D. reflexivity.
Qed.
End Report.
End PipelineStoreBefore.
