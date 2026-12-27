From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

Import Bus.

From Huma Require Import HumaDutTrace HumaDutStqStaRequest HumaDutStqStaResult.
Import StqStaRequest.

From Huma Require Import HumaDutNpcDeepStaTlbMode.
Import NpcDeepStaTlbMode.

Import HumaNative.

From Huma Require Import HumaDutNpcDeepStaTlbSv32 HumaDutNpcDeepStaTlbLane
 HumaDutPipelineStorePhysical HumaDutStqStaReference.
Import NpcDeepStaTlbSv32 NpcDeepStaTlbLane.

From Huma Require Import HumaDutNpcDeepStaTlbMap HumaDutPriority HumaDutSlots HumaDutGprOrigin
 HumaDutGprOriginMatch HumaDutStqFastTypeQNoA HumaDutIrqWinner HumaDutPipelineStoreReport
 HumaDutStqProtocol HumaDutLoadHistory HumaDutMatchPath HumaDutPipelineAddress
 HumaDutStqFastTypeQBPayload HumaDutStqFastTypeQBPayloadAge HumaDutStqFastTypeQBPayloadRoutes
 HumaDutStqStaStage.
Module NpcDeepStaTlbStore.
Import NpcDeepStaTlbMap StqFastTypeQBPayload StqFastTypeQBPayloadAge.
Definition selected env s j i k n:=(n<3)%nat /\
 StqStaResult.grant (fst(s k)) (qid s j i)=Some (path_at n) /\
 NpcDeepStaTlbMode.valid (fst(s k)) (path_at n) /\
 (forall t,(k<t<j)%nat -> StqFastTypeQBPayloadRoutes.response env s j i t=None).
Definition match_va env s j k n:=
 request_at env s k (path_at n)=StqStaReference.sum (fst(s(S j))).
Definition inputs env s j i:=
 forall a b,span env s j i a b ->
 forall m p,last (sta env s j i) a j m p -> StqStaStage.member_port p ->
 trigger env s m p -> links s j i m p ->
 forall k n,(S m<=k<j)%nat -> selected env s j i k n ->
 match_va env s j k n /\ aligned (fst(s j)) i (fst(s k)) n.
Section Run.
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
Theorem response : PipelineStoreReport.safe env s j -> inputs env s j i ->
 PipelineAddress.response_ok env s j i.
Proof.
 intros S0 Y a b A m p M P T X k v R W Z.
 pose proof (MatchPath.earlier _ _ _ _ k L ltac:(lia)) as D.
 destruct (returned _ _ _ _ (qid s j i) v D W) as (n&O&B&C&H).
 destruct (Y a b A m p M P T X k n R (conj O (conj B (conj C Z)))) as [V G].
 unfold match_va in V.
 rewrite H,(match_pa _ _ _ _ _ G),V.
 symmetry. exact (PipelineStorePhysical.address _ _ _ _ L E N F I K S0).
Qed.
End Run.
End NpcDeepStaTlbStore.
