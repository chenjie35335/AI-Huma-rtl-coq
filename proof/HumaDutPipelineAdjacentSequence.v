From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutPc.
Import Bus.

From Huma Require Import HumaDutMatchFtqLogic.

Import MatchFtqBus.

From Huma Require Import HumaDutLoadCore HumaDutStqWrite.
Import LoadLogic.
From Huma Require Import HumaDutExMulMask.

From Huma Require Import HumaDutMatchFront HumaDutWbRobRetained HumaDutRobDoneEnqueue.
Import MatchFront.

From Huma Require Import HumaDutMatchPipeEdge.
Import ExMulMask.
From Huma Require Import HumaDutNpcDeepJalIbEntry.
Import NpcDeepJalIbEntry.
From Huma Require Import HumaDutNpcDeepJalIbMux.
Import NpcDeepJalIbMux.
From Huma Require Import HumaDutNpcDeepJalIbTable HumaDutNpcDeepJalIbSelected.
Import NpcDeepJalIbTable NpcDeepJalIbSelected.

From Huma Require Import HumaDutNpcDeepJalIbQueue.
Import NpcDeepJalIbQueue MatchPipeEdge.

From Huma Require Import HumaDutNpcDeepJalIbRank.
Import NpcDeepJalIbRank.
From Huma Require Import HumaDutNpcDeepJalIbCompare.
Import NpcDeepJalIbCompare.
From Huma Require Import HumaDutPipelineLastRob HumaDutPipelineLastIb HumaDutPipelineLastRank
 HumaDutNpcDeepJalIbUnique HumaDutNpcDeepJalIbAgePush HumaDutNpcDeepJalIbEntry HumaDutPipelineTimes HumaDutNpcDeepLifeWindow HumaDutNpcDeepJalIbAgePrefix HumaDutRobDoneEnqueue HumaDutWbRobRetained.
From Huma Require Import HumaDutMatchFtqOrigin HumaDutFrontRetired HumaDutPipelineValid HumaDutMatchDecodeBus
 HumaDutMatchRobPath HumaDutMatchFtqRead HumaDutMatchFtqEdge HumaDutNpcDeepJalIbOrigin
 HumaDutNpcDeepJalIbAgeLive HumaDutNpcDeepJalIbAgeOrigin HumaDutNpcDeepJalIbAgeNext
 HumaDutNpcDeepJalIbAgeDepth HumaDutRobDoneTally.
From Huma Require Import HumaDutPipelineAdjacentLane HumaDutPipelineAdjacentRank HumaDutPipelineAdjacentOrigin
 HumaDutPipelineAdjacentRob HumaDutPipelineRetired HumaDutStqFastTypeQBSpan HumaDutStqFastTypeQBOrder
 HumaDutStqFastTypeQBDispatchOrder HumaDutStqFastTypeQBNoKill HumaDutStqFastTypeQNoA
 HumaDutNpcDeepJalIbAgePop HumaDutNpcDeepJalIbAgeTail HumaDutContNextGate.
From Huma Require Import HumaDutPipelineAdjacentRepair HumaDutStqFastTypeQBTime HumaDutStqFastTypeQBPack.

From Huma Require Import HumaDutPipelineAdjacentCursor HumaDutPipelineAdjacentNeighbor HumaDutPipelineAdjacentSeam HumaDutPipelineAdjacentPosition
 HumaDutPipelineAdjacentPredecessor HumaDutPipelineAdjacentBoundary HumaDutStqFastTypeQBBirth
 HumaDutRobDonePhysical HumaDutWbRobGeneration HumaDutCsrIrq HumaDutReadRoute.

From Huma Require Import HumaDutFrontPacket HumaDutNpcDeepJalIbAgeCapacity HumaDutPipelineAdjacentBetween HumaDutPipelineAdjacentEnd HumaDutPipelineAdjacentFlow.
Module PipelineAdjacentSequence.
Import NpcDeepJalIbAgeLive NpcDeepJalIbAgeNext MatchFtqRead PipelineAdjacentRank NpcDeepJalIbAgePop.
Lemma origin s j i a m h g:source s j i a m g ->
 MatchFtqOrigin.last_write s j (ftq (cycle s j) i) h -> g=h.
Proof.
 intros (H&X&W&T&_) (A&B&C).
 destruct (Nat.lt_trichotomy g h) as [K|[K|K]];auto.
 - specialize (T h ltac:(lia)). rewrite X in T. exfalso. exact (Bool.diff_false_true (eq_trans (eq_sym T) B)).
 - specialize (C g ltac:(lia)). rewrite <-X in C. exfalso. exact (Bool.diff_false_true (eq_trans (eq_sym C) W)).
Qed.
Theorem packets init env s j i:
 DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j -> (i<7)%nat ->
 ContGate.rst (cycle s j)=true -> ContGate.active (cycle s j) (S i)=true ->
 ftq (cycle s j) i<>ftq (cycle s j) (S i) ->
 PipelineAdjacentFlow.redirect s j i=None ->
 forall h r, MatchFtqOrigin.last_write s j (ftq (cycle s j) i) h ->
 MatchFtqOrigin.last_write s j (ftq (cycle s j) (S i)) r ->
 PipelineAdjacentBetween.consecutive env s h r.
Proof.
 intros L N I R A F D h r H K.
 destruct (PipelineAdjacentBoundary.pair _ _ _ _ _ L N I R A) as (a&m&b&n&U&V&D0&E&Y&Z&G).
 destruct (PipelineAdjacentSeam.chosen_at _ _ _ _ _ _ _ L U D0 Y) as (u&S0&T&M&X).
 destruct (PipelineAdjacentSeam.chosen_at _ _ _ _ _ _ _ L V E Z) as (v&S1&T1&P&O).
 pose proof (origin _ _ _ _ _ _ _ S0 H) as J. subst u.
 pose proof (origin _ _ _ _ _ _ _ S1 K) as J. subst v.
 destruct S0 as (_&First&_). destruct S1 as (_&Second&_).
 assert (Diff:h<>r) by congruence.
 pose proof (MatchRobPath.bounds _ _ _ _ _ _ D0) as [_ D1].
 pose proof (MatchRobPath.bounds _ _ _ _ _ _ E) as [_ E0].
 apply (PipelineAdjacentBetween.gap init env s a (Z.of_nat m) h r
   (WbRobRetained.prefix _ _ _ _ a L ltac:(lia)) T Diff ltac:(lia) X).
 destruct G as [[-> ->]|(AB&->&x&Sx&Gx&Tx)].
 - rewrite Nat2Z.inj_succ in O,P. exact (or_introl (conj P O)).
 - destruct (PipelineAdjacentEnd.uninterrupted _ _ _ _ _ _ _ _ _ L N I R A D0 E) as [Run|Clear].
   2:{ destruct (PipelineAdjacentFlow.repair _ _ _ _ L N i I R A a b Clear) as [w [C _]]. congruence. }
   destruct Tx as [[-> Eq]|C].
   + rewrite <-Eq.
     exact (PipelineAdjacentBetween.at_head _ _ _ a b r (WbRobRetained.prefix _ _ _ _ b L ltac:(lia)) ltac:(lia)
       Run Gx (or_introl (conj P O))).
   + specialize (Run x Sx). unfold running in Run. rewrite C,andb_false_r in Run;discriminate.
Qed.

Theorem paths init env s j i:
 DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j -> (i<7)%nat ->
 ContGate.rst (cycle s j)=true -> ContGate.active (cycle s j) (S i)=true ->
 ftq (cycle s j) i<>ftq (cycle s j) (S i) ->
 PipelineAdjacentFlow.redirect s j i=None ->
 forall h r k t p k' t' p',FrontPacket.path env s j (ftq (cycle s j) i) h k t p ->
 FrontPacket.path env s j (ftq (cycle s j) (S i)) r k' t' p' ->
 (h<r)%nat /\ (forall v,(h<=v<r)%nat -> running env s v=true) /\
 (forall v,(h<v<r)%nat -> NpcDeepJalIbAgePush.push (cycle s v)=0 /\ MatchFtqBus.enabled (cycle s v)=false).
Proof.
 intros L N I R A F D h r k t p k' t' p' (_&_&_&H&_) (_&_&_&K&_).
 destruct (packets _ _ _ _ _ L N I R A F D h r H K) as (B&C&S).
 split;[exact B|]. split;[exact C|]. intros v V. specialize (S v V). split;[exact S|].
 pose proof (proj1 K).
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ v L ltac:(lia))) as [d O].
 pose proof (NpcDeepJalIbAgeTail.count d (cycle s v) O) as W.
 unfold NpcDeepJalIbAgeCapacity.alloc in W. rewrite S in W.
 destruct (enabled (cycle s v));[cbn in W;lia|reflexivity].
Qed.
End PipelineAdjacentSequence.
