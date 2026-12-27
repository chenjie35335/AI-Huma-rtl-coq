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
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutPriority.

From Huma Require Import HumaDutCsrEvent.

From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutLoadTrace.

From Huma Require Import HumaDutPipelineFetchReport HumaDutPipelineWidth HumaDutGprOrigin
 HumaDutGprOriginMatch HumaDutStqFastTypeQNoA HumaDutIrqWinner HumaDutFaultData.

From Huma Require Import HumaDutLoadDecode.

From Huma Require Import HumaDutPipelineSv32Load.
From Huma Require Import HumaDutPipelineLoadPorts HumaDutStoreTrace HumaDutStoreDecode.
Module PipelineLoadReport.
Section Report.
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
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.

Definition safe:=PipelineFetchReport.accepts old i=true /\ FaultData.aligned st /\
 PipelineSv32Load.permit old i=true.
Definition ports:=forall n,(n=17 \/ n=18 \/ 21<=n<=25 \/ 62<=n<=66)%nat ->
 PhysicalEvent.passes st n.
Lemma suppressed n:safe -> (21<=n<=23)%nat -> PhysicalEvent.passes st n.
Proof.
 intros (V&A&D) B. refine (LoadTrace.activate _ _ _ _ n L ltac:(lia) _). intros d H Act.
 pose proof (proj1 (PipelineLoadPorts.enabled _ _ _ _ L E N F I K V A D)) as W.
 pose proof (proj1 (StoreDecode.trace _ _ _ _ L Act)) as Y. fold st in Y.
 unfold StoreDecode.enabled,LoadDecode.writing in Y.
 fold st in W.
 rewrite (LoadDecode.no_store _ W),andb_false_r in Y.
 destruct (StoreTrace.no_payload d st H Y) as (R&S&T).
 assert (n=21 \/ n=22 \/ n=23)%nat as [->|[->| ->]] by lia;assumption.
Qed.
Theorem priority : ports <-> safe.
Proof.
 pose proof (PipelineSv32Load.load25 _ _ _ _ L E N F I K) as Y.
 split;[intro P;exact (proj1 Y (P 25%nat ltac:(lia)))|].
 intros [U [B M]] n H.
 destruct H as [->|[->|[R|R]]].
 - exact (PipelineLoadPorts.checker17 _ _ _ _ L E N F I K U B M).
 - exact (PipelineLoadPorts.disabled _ _ _ _ L E N F I K U B M).
 - destruct (Nat.eq_dec n 25) as [->|T];[exact (proj2 Y (conj U (conj B M)))|].
   destruct (Nat.eq_dec n 24) as [->|J];[exact (PipelineLoadPorts.next _ _ _ _ L E N F I K U B M)|].
   exact (suppressed n (conj U (conj B M)) ltac:(lia)).
 - exact (PipelineWidth.sources _ _ _ _ L N n R).
Qed.
End Report.
End PipelineLoadReport.
