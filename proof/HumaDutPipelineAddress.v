From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutSlots.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutEdgeRetire.

From Huma Require Import HumaDutPriority.

From Huma Require Import HumaDutStqProtocol.
From Huma Require Import HumaDutCsrIrq.

From Huma Require Import HumaDutCsrIrq.

From Huma Require Import HumaDutStqStaWitness.
From Huma Require Import HumaDutStqProtocol.

From Huma Require Import HumaDutStoreSingle HumaDutFetchLine HumaDutCsrEvent HumaDutUpstream
 HumaDutSequential HumaDutCsrIrq.
From Huma Require Import HumaDutStqFastTypeQNoA HumaDutFrontRetired HumaDutGprOrigin
 HumaDutGprOriginMatch.
From Huma Require Import HumaDutStqProtocol.

From Huma Require Import HumaDutStqFastTypeQBPayload HumaDutStqFastTypeQBPayloadAge
 HumaDutStqFastTypeQBPayloadFault HumaDutStqFastTypeQBPayloadFinal HumaDutStqFastTypeQBPayloadReady
 HumaDutStqFastTypeQBPayloadRoutes HumaDutStqFastTypeQBPayloadSeen HumaDutStqFastTypeQBSourceControl
 HumaDutStqFastTypeQBSingleControl HumaDutStqFastTypeQBSingleClosed HumaDutStqStaStage
 HumaDutStqStaWitness HumaDutStqStaResult HumaDutLoadAddress.
From Huma Require Import HumaDutStqFastTypeQBFPacket.
Module PipelineAddress.
Import StqFastTypeQBPayload StqFastTypeQBPayloadAge StqFastTypeQBPayloadFault StqFastTypeQBPayloadFinal.
Definition response_ok := StqFastTypeQBFPacket.response_ok.
Theorem checker21 init env s j :
 DutTrace.legal init env s (S j) -> StqFastTypeQNoA.rv32im s j ->
 let i:=Slots.slot (env (S j)) in let old:=fst(s j) in let st:=fst(s(S j)) in
 (Priority.event (env j) (env (S j)) old i ->
 CsrIrq.arbitration old st /\ (StqProtocol.fires st i=true ->
 response_ok env s j i)) ->
 PhysicalEvent.passes st 21.
Proof.
 intros L N i old st K. refine (StoreSingle.on_trace _ _ _ _ 21%nat L ltac:(cbn;auto) _).
 intro E. destruct (K E) as [C Y].
 change (StqProtocol.fires st i=true -> StqStaResult.pa env s j (qid s j i)=LoadAddress.address st).
 intro Fire. pose proof (Y Fire) as A.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as R.
 pose proof (FrontRetired.pending _ _ _ _ P R) as U.
 pose proof (Upstream.store_fire _ _ _ _ L (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) C) as B.
 fold old st i in B. rewrite B,andb_true_iff,negb_true_iff in Fire. destruct Fire as [S0 T].
 pose proof (FrontRetired.history _ _ _ _ P N) as H.
 pose proof (FrontRetired.active _ _ _ _ L E H) as G.
 pose proof (proj1 (FrontRetired.exact_word _ _ _ _ i P G)) as D.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I. fold i in I.
 unfold StqProtocol.raw_key,st in S0.
 rewrite (FetchLine.previous _ _ _ _ _ L I),(Sequential.instruction _ _ _ _ _ P I),<-D in S0.
 destruct (StqFastTypeQBFPacket.address _ _ _ _ _ L E R U T S0 A) as [(Act&Acc&Store&Bare&Path)|Ok];[|exact Ok].
 rewrite <- (StqStaResult.exact_pa _ _ _ _ _ P).
 exact (StqStaWitness.physical _ _ _ _ _ L Act Acc Store Bare Path).
Qed.
End PipelineAddress.
