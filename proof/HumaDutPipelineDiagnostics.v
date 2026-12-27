From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutPipelineTrapTop HumaDutStateNextAge
 HumaDutCsrPathIqAfterDisjoint HumaDutStqFastMap HumaDutStqFastTypeQNoA
 HumaDutEdge HumaDutRefinement HumaDutMatchSource HumaDutMemReadyFinal
 HumaDutContLast HumaDutContAdjacent HumaDutWbRobRetained HumaDutPipelineRetirement.
From Huma Require Import HumaDutPipelineLanes.
From Huma Require Import HumaDutPipelineStoreDone HumaDutMemReady HumaDutMemReadyRing HumaDutMemReadyStore
 HumaDutMemReadyDone HumaDutMemReadyPayload HumaDutMemReadyPermit HumaDutLdEnable
 HumaDutContNextGate HumaDutIrqWinner.
From Huma Require Import HumaDutPipelineFtqFault HumaDutPipelineAdjacent
 HumaDutContNextGate HumaDutNpc HumaDutBus HumaDutPc.
From Huma Require Import HumaDutPipelineLoadComplete.
From Huma Require Import HumaDutPipelineAdjacentContinuity HumaDutPipelineCrossLine.
From Huma Require Import HumaDutSafety.
Module PipelineDiagnostics.
Lemma absent init env s t:DutTrace.legal init env s (S(S t)) ->
 StqFastTypeQNoA.rv32im s (S(S t)) ->
 DutTrace.signal (env (S(S t))) reset_n_id 1 1 ->
 DutTrace.signal (env (S t)) reset_n_id 1 1 ->
 ~StateNextAge.collision env s (S t).
Proof.
 intros L N U V (r&n&z&B&_&A&_&_&_&Y&_).
 pose proof (StqFastMap.architectural _ _ _ _ r L B) as R.
 pose proof (CsrPathIqAfterDisjoint.protected _ _ _ _ r L U V
    (or_introl (StqFastTypeQNoA.plain _ _ _ _ L N)) B) as H.
 cbv zeta in H. rewrite R in H. rewrite (H A) in Y. contradiction.
Qed.
Theorem gpr init env s j:DutTrace.legal init env s j ->
 StqFastTypeQNoA.rv32im s (Nat.pred j) ->
 DutTrace.guarded (fst(s j)) (nth 112 assert_ports (0,0)).
Proof.
 intros L N. apply (proj2 (StateNextAge.on_trace _ _ _ _ L)).
 intros _ t J U V _. subst j. exact (absent _ _ _ _ (DutEdge.previous _ _ _ _ L) N U V).
Qed.
Theorem store_ports init env s j:DutTrace.legal init env s j ->
 StqFastTypeQNoA.rv32im s j -> forall i,(i<8)%nat ->
 DutTrace.guarded (fst(s j)) (MemReady.port (MemReadyStore.pos i)).
Proof.
 intros L N i I. apply (proj2 (MemReadyRing.on_trace _ _ _ _ i L I)).
 intros R C P. apply (proj2 (MemReadyPermit.readiness _ _ _ _ i L R)).
 exact (PipelineStoreDone.ready _ _ _ _ L N i I R C
   (proj1 (MemReadyPermit.permission _ _ _ _ i L I R C) P)).
Qed.
Lemma queues init env s j:DutTrace.legal init env s j ->
 StqFastTypeQNoA.rv32im s j ->
 forall i,(i<8)%nat -> MemReadyFinal.slot s j i.
Proof.
 intros L N i I R _. split.
 - exact (PipelineStoreDone.ready _ _ _ _ L N i I R).
 - exact (PipelineLoadComplete.ready _ _ _ _ i L N I R).
Qed.
Theorem memory_ports init env s j:DutTrace.legal init env s j ->
 StqFastTypeQNoA.rv32im s j ->
 forall u,(u<16)%nat -> DutTrace.guarded (fst(s j)) (MemReady.port u).
Proof.
 intros L N. exact (proj2 (MemReadyFinal.on_trace _ _ _ _ L) (queues _ _ _ _ L N)).
Qed.
(* The next occupied cycle is compared against the last retiring lane,
   with the redirect taking precedence over both ordinary PC cases. *)
Definition next:=PipelineCrossLine.expected.
Definition cross (s:nat->IFF) j:=let st:=fst(s j) in
 ContGate.rst st=true -> ContGate.active st O=true ->
 forall t i,ContLast.latest s j t i -> ContGate.cur st O=next (fst(s t)) i.
Lemma boundary init env s j:DutTrace.legal init env s j ->
 StqFastTypeQNoA.rv32im s j -> (ContLast.link env s j <-> cross s j).
Proof.
 intros L N.
 assert (Y:forall t i,ContLast.latest s j t i -> Npc.result (fst(s t)) i=next (fst(s t)) i).
 { intros t i (T&R&[I [A _]]&_). apply Z.eqb_eq in A.
   pose proof (WbRobRetained.prefix _ _ _ _ t L ltac:(lia)) as P.
   pose proof (proj2 (PipelineAdjacent.lane_pc _ _ _ _ P ltac:(intros a m X;apply N;lia) i I R A)) as F.
   unfold Npc.result,Npc.advance. rewrite F. reflexivity. }
 split;intros D R A t i H;specialize (D R A t i H);apply Z.eqb_eq in A;
 pose proof (proj1 (PipelineAdjacent.lane_pc _ _ _ _ L N O ltac:(lia) R A)) as C.
 - rewrite C,<- (Y t i H). exact D.
 - exact (eq_trans (eq_sym C) (eq_trans D (eq_sym (Y t i H)))).
Qed.
Definition line_conflict s j:=exists i,(i<7)%nat /\ PipelineAdjacentContinuity.clipped s j i.
Definition remaining s j:=~PipelineCrossLine.conflict s j /\ ~line_conflict s j.
Theorem previous init env s j:DutTrace.legal init env s j ->
 StqFastTypeQNoA.rv32im s j ->
 (ContGate.diagnostic (fst(s j)) 71 <-> ~PipelineCrossLine.conflict s j).
Proof.
 intros L N. rewrite (ContLast.equivalent _ _ _ _ L (PipelineFtqFault.all_slots _ _ _ _ L N)),
   (boundary _ _ _ _ L N). exact (PipelineCrossLine.reduction _ _ _ _ L N).
Qed.
Theorem residual init env s j:DutTrace.legal init env s j ->
 StqFastTypeQNoA.rv32im s j ->
 (Refinement.residual env s j <-> remaining s j /\ ~PipelineTrapTop.conflict env s j).
Proof.
 intros L N. rewrite (PipelineTrapTop.residual _ _ _ _ L).
 pose proof (proj1 (StateNextAge.on_trace _ _ _ _ L) (gpr _ _ _ _ L ltac:(intros t i T;apply N;lia))) as G.
 pose proof (PipelineFtqFault.all_slots _ _ _ _ L N) as F.
 assert (A:(forall i,(i<7)%nat -> ContAdjacent.path env s j i) <->
           ~line_conflict s j).
 { assert (U:forall i,(i<7)%nat ->
     (ContAdjacent.path env s j i <-> ~PipelineAdjacentContinuity.clipped s j i)).
   { intros i I. rewrite (PipelineAdjacent.reduce _ _ _ _ L N i I).
     exact (PipelineAdjacentContinuity.reduce _ _ _ _ L N i I). }
   split.
   - intros D (i&I&X). exact (proj1 (U i I) (D i I) X).
   - intros D i I. apply (proj2 (U i I)). intro X. apply D. now exists i. }
 unfold remaining,PipelineTrapTop.rest. pose proof (queues _ _ _ _ L N) as Q. assert (B:cross s j <-> ~PipelineCrossLine.conflict s j)
   by exact (PipelineCrossLine.reduction _ _ _ _ L N).
 rewrite (boundary _ _ _ _ L N),B,A. tauto.
Qed.
Definition conflict env s j:=PipelineCrossLine.conflict s j \/
 line_conflict s j \/ PipelineTrapTop.conflict env s j.
Theorem adapter init env s j:DutTrace.legal init env s j ->
 StqFastTypeQNoA.rv32im s j ->
 (Safety.diagnostics (fst(s j)) <-> ~conflict env s j).
Proof.
 intros L N. rewrite (Refinement.diagnostics _ _ _ _ L),(residual _ _ _ _ L N).
 unfold remaining,conflict. tauto.
Qed.
End PipelineDiagnostics.
