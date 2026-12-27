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
Module PipelineStoreStrobe.
Lemma packed f off y : HumaStore.aligned f off -> 0<=y<2^32 ->
 HumaStore.aligned_data f off y=Z.shiftl (y mod 2^(HumaStore.width f)) (8*off).
Proof.
 intros [[-> B]|[[-> [-> | ->]]|[-> ->]]] Y.
 - change (Z.shiftl (y mod 256) (8*off) mod 2^32=Z.shiftl (y mod 256) (8*off)).
   assert (off=0 \/ off=1 \/ off=2 \/ off=3) as [->|[->|[->| ->]]] by lia;
   apply Z.mod_small;rewrite Z.shiftl_mul_pow2 by lia;pose proof (Z.mod_pos_bound y 256 ltac:(lia));lia.
 - change (Z.shiftl (y mod 65536) 0 mod 2^32=Z.shiftl (y mod 65536) 0).
   apply Z.mod_small;rewrite Z.shiftl_0_r;pose proof (Z.mod_pos_bound y 65536 ltac:(lia));lia.
 - change (Z.shiftl (y mod 65536) 16 mod 2^32=Z.shiftl (y mod 65536) 16).
   apply Z.mod_small;rewrite Z.shiftl_mul_pow2 by lia;pose proof (Z.mod_pos_bound y 65536 ltac:(lia));lia.
 - change (y=Z.shiftl (y mod 2^32) 0). rewrite Z.shiftl_0_r,Z.mod_small by lia. reflexivity.
Qed.
Import StqProtocol.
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
Lemma address : PipelineAddress.response_ok env s j i -> StqTrace.pa old q=LoadAddress.address st.
Proof.
 intro R. pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as U.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as J.
 pose proof (proj1 (StqTrace.on_trace _ _ _ _ _ P J)) as Q.
 pose proof (proj1 (OrdinaryEntry.quiet _ _ _ _ L E F I)) as T.
 pose proof (proj1 (PipelineStorePorts.decoded _ _ _ _ L E N F I K)) as Y. fold i x in Y.
 assert (B:stores (LoadHistory.key (MatchReplay.dispatched s j i))=true) by now rewrite Y.
 refine (eq_trans (proj1 (proj2 (StqHistory.on_trace _ _ _ _ q P Q))) _).
 rewrite (proj1 (StqStaHistory.history _ _ _ _ q P Q)).
 destruct (StqFastTypeQBFPacket.address _ _ _ _ _ L E U (FrontRetired.pending _ _ _ _ P U) T B R)
   as [(Act&Acc&Store&Bare&Path)|Ok].
 - exact (StqStaWitness.physical _ _ _ _ _ L Act Acc Store Bare Path).
 - rewrite (StqStaResult.exact_pa _ _ _ _ q P). exact Ok.
Qed.
Hypothesis G:PhysicalEvent.passes st 25.
Lemma allowed : PipelineFetchReport.accepts old i=true /\ FaultData.aligned st /\ FaultData.permitted st=true.
Proof. exact (proj1 (PipelineFetchReport.store25 _ _ _ _ L E N F I K) G). Qed.
Lemma masks : StqFastTypeQBSingleChecker.masks old st i.
Proof. destruct allowed as [V [A D]]. exact (PipelineStoreMasks.masks _ _ _ _ L E N F I K V A D). Qed.
Lemma alignment : HumaStore.aligned (StqTrace.func old q) (LoadAddress.address st mod 4).
Proof.
 destruct allowed as [V [A D]].
 pose proof (PipelineStoreMasks.accepted _ _ _ _ L E N F I K V A D) as Fire. fold st i in Fire.
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as Act.
 destruct (StqProtocol.fetch _ _ _ _ L Act) as [En Size]. fold st i in En,Size.
 specialize (Size Fire). rewrite Fire in En. unfold StoreDecode.enabled,LoadDecode.writing in En.
 rewrite !andb_true_iff in En. destruct En as [[Acc Store] _].
 destruct masks as (_&Not3&W&_). fold q in Not3,W.
 assert (C:0<=StqTrace.func old q<4) by (unfold StqTrace.func,StqTrace.ff;apply Z.mod_pos_bound;lia).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj2 (proj2 (PipelineStorePorts.clear _ _ _ _ L E N F I K V A D))) as Z.
 assert (B:flag st 99521=false) by (unfold flag;fold st in Z;rewrite Z;reflexivity).
 destruct (StoreLanes.physical d st H Act Acc (or_intror Store) B) as [_ [X Y]].
 rewrite (StoreDecode.width_ok _ Store),Size in X,Y.
 apply StqFastPayload.aligned;[lia|rewrite W;exact X|rewrite W;exact Y].
Qed.
Theorem strb : PipelineAddress.response_ok env s j i ->
 StqFastOutputs.full old i=StqFastOutputs.strb old i /\
 StqFastOutputs.strb old i=Z.shiftl (Z.ones (bits (raw_key st i)/8)) (LoadAddress.address st mod 4).
Proof.
 intro R. destruct masks as (_&_&_&_&_&_&M). fold q in M. rewrite (address R) in M. exact (M alignment).
Qed.
Theorem payload : PipelineAddress.response_ok env s j i -> PipelineStore.supported env s j i x ->
 StqFastOutputs.aligned_data old i =
 Z.shiftl (Z.land (StoreDecodeData.rs2 st) (StqFastOutputs.mask old i)) (8*(LoadAddress.address st mod 4)).
Proof.
 intros R U. destruct allowed as [V [A D]].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as Plain.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as J.
 pose proof (PipelineStoreMasks.accepted _ _ _ _ L E N F I K V A D) as Fire.
 pose proof (PipelineWidth.instruction _ _ _ _ L N E) as [M X].
 pose proof (proj1 (PipelineStorePorts.decoded _ _ _ _ L E N F I K)) as Y.
 pose proof (PipelineStore.replay _ _ _ _ _ _ L E J Plain Y U) as Data.
 rewrite X in Data.
 pose proof (StqFastTypeQBHeldChecker.field _ _ _ _ L Plain (FrontRetired.pending _ _ _ _ P Plain)
    E (proj1 (OrdinaryEntry.quiet _ _ _ _ L E F I)) M (fun _=>Data) Fire) as Eq.
 change (StqHistory.replayed s j q 2 32 StqWrite.data_in mod 2^(bits (raw_key st i))=
   StoreDecodeData.rs2 st mod 2^(bits (raw_key st i))) in Eq.
 rewrite <- (proj1 (StqHistory.on_trace _ _ _ _ q P (proj1 (StqTrace.on_trace _ _ _ _ _ P J)))) in Eq.
 fold old in Eq. destruct masks as (_&_&W&_&Mask&_). fold q in W.
 pose proof (proj1 (proj2 (StqFastOutputs.on_trace _ _ _ _ _ P J))) as Out. fold old i q in Out.
 rewrite Out,(address R),(packed _ _ _ alignment),W,Eq,Mask.
 - assert (Z0:MemStep.mask (raw_key st i)=Z.ones (bits (raw_key st i))).
   { unfold MemStep.mask,bits. destruct (8227=?raw_key st i),(4131=?raw_key st i);reflexivity. }
   rewrite Z0,Z.land_ones;[reflexivity|unfold bits;repeat destruct (_=?_);lia].
 - unfold StqTrace.operand,StqTrace.ff. apply Z.mod_pos_bound;lia.
Qed.
End Report.
End PipelineStoreStrobe.
