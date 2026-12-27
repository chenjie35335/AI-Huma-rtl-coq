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
From Huma Require Import HumaDutPriority HumaDutEdgeRetire.

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutFaultFetch HumaDutLoadDecode HumaDutLoadFetch.
From Huma Require Import HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutIrqWinner HumaDutOrdinaryEntry HumaDutGprOrigin
 HumaDutGprOriginMatch HumaDutStqFastTypeQNoA.

From Huma Require Import HumaDutPipelineFetchReport HumaDutPipelineStoreMasks.
From Huma Require Import HumaDutPipelineStoreReport.
From Huma Require Import HumaDutNpcDeepStaTlbDispRef HumaDutNpcDeepStaTlbDispValue
 HumaDutNpcDeepStaTlbDispDecode HumaDutStqFastTypeStore HumaDutStqFastTypeQBPayload
 HumaDutStqFastTypeQBWidthHistory HumaDutStqFastTypeQOrigin HumaDutStqStaStage
 HumaDutStqStaReg HumaDutEdge HumaDutPc.
Module NpcDeepStaTlbDispRetire.
Section Store.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis K:StqProtocol.stores (LoadHistory.key x)=true.
Theorem checked : PipelineStoreReport.safe env s j ->
 word st 21386=NpcDeepStaTlbDispDecode.displacement x /\ 0<=word st 21386<2^32.
Proof.
 intros [V _]. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 split;[|exact (proj1 (PhysicalPc.get d st H 21386 32 465 217 ltac:(vm_compute;auto)))].
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as Act.
 unfold old,i in V. rewrite <- (PipelineFetchReport.selected _ _ _ _ L) in V.
 destruct (FaultFetch.clear d st H Act (proj2 (OrdinaryEntry.quiet _ _ _ _ L E F I)) V) as [B _].
 pose proof (LoadFetch.fetch _ _ _ _ L Act) as Y. fold st i in Y. rewrite B in Y.
 assert (D:word st 209152=x).
 { rewrite Y. exact (PipelineStoreMasks.raw _ _ _ _ L E N). }
 assert (S0:LoadDecode.store st=true).
 { unfold LoadDecode.store,hit. rewrite LoadHistory.canonical,D. exact K. }
 rewrite (NpcDeepStaTlbDispRef.bus d st H Act B S0 ltac:(rewrite D;exact (StqFastTypeStore.store_opcode _ K))),D.
 reflexivity.
Qed.
Theorem equal t k m p : PipelineStoreReport.safe env s j ->
 StqFastTypeQBPayload.span env s j i (S t) k -> (m<j)%nat ->
 StqStaStage.member_port p -> StqFastTypeQBWidthHistory.routed env s m p t k ->
 StqFastTypeQOrigin.kind (fst(s(S t))) k=6 ->
 StqStaReg.sent (fst(s m)) p StqStaReg.disp=word st 21386.
Proof.
 intros A B M P R C. destruct (checked A) as [D Y].
 rewrite (NpcDeepStaTlbDispValue.value _ _ _ _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) B M P R C).
 fold x. rewrite <-D. exact (Z.mod_small _ _ Y).
Qed.
End Store.
End NpcDeepStaTlbDispRetire.
