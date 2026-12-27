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
Module PipelineStoreLanes.
Import StqProtocol PipelineStoreStrobe.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let q:=StqTrace.qid old i.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis K:StqProtocol.stores (LoadHistory.key x)=true.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Lemma payload:PipelineStoreReport.safe env s j -> PipelineStoreExact.agree old st i ->
 PipelineStoreReport.lanes env s j.
Proof.
 intros S0 [Addr Eq].
 pose proof (proj2 (PipelineSv32Store.store25 _ _ _ _ L E N F I K) S0) as G.
 destruct (PipelineStoreStrobe.allowed _ _ _ _ L E N F I K G) as [V [A D]].
 pose proof (PipelineStoreStrobe.masks _ _ _ _ L E N F I K G) as Masks.
 pose proof (PipelineStoreStrobe.alignment _ _ _ _ L E N F I K G) as Align.
 refine (conj (PipelineStoreMasks.enable _ _ _ _ L E N F I K) (conj Masks _)).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as J.
 pose proof (PipelineStoreMasks.accepted _ _ _ _ L E N F I K V A D) as Fire.
 pose proof (proj2 (StqProtocol.fetch _ _ _ _ L (proj2 (EdgeRetire.active_iff _ _ _ _ L) E)) Fire) as Size.
 destruct Masks as (_&_&W&_&Mask&_&M).
 fold old st i q in Addr,Eq,Size,W,M,Mask,Align. rewrite Size in Eq.
 rewrite Addr in M. destruct (M Align) as [Full Strb].
 refine (conj Full (conj Strb _)).
 pose proof (proj1 (proj2 (StqFastOutputs.on_trace _ _ _ _ _ P J))) as Out. fold old i q in Out.
 fold old st i q. rewrite Out,Addr,(packed _ _ _ Align),W,Eq,Mask.
 - assert (Z0:MemStep.mask (raw_key st i)=Z.ones (bits (raw_key st i))).
   { unfold MemStep.mask,bits. destruct (8227=?raw_key st i),(4131=?raw_key st i);reflexivity. }
   rewrite Z0,Z.land_ones;[reflexivity|unfold bits;repeat destruct (_=?_);lia].
 - unfold StqTrace.operand,StqTrace.ff. apply Z.mod_pos_bound;lia.
Qed.
Theorem exact:PhysicalChecker.checked st -> PipelineStoreReport.lanes env s j.
Proof.
 intro C.
 destruct (proj1 (PipelineStoreExact.checker _ _ _ _ L E N0 F I K) C) as [[S0 _] [_ [Addr Eq]]].
 exact (payload S0 (conj Addr Eq)).
Qed.
End Report.
End PipelineStoreLanes.
