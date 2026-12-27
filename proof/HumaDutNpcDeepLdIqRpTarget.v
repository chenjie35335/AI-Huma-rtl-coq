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
From Huma Require Import HumaDutFrame.
Import Frame.
From Huma Require Import HumaDutBus.
Import Bus.

From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutExLoadMux.
From Huma Require Import HumaDutLdOwnerUpdate HumaDutMatchDecodeBus.
From Huma Require Import HumaDutNpcDeepLdState HumaDutNpcDeepLdFlush.

From Huma Require Import HumaDutNpcDeepLdKeep HumaDutNpcDeepLdIqLsuBack HumaDutMatchDecodeBus.
From Huma Require Import HumaDutNpcDeepLdIqRpLive HumaDutPipelineRpUnique HumaDutPipelineAgState
 HumaDutPipelineL1Unique HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutNpcDeepLdIqRpResident HumaDutNpcDeepLdIqRpAg
 HumaDutNpcDeepLdIqLsuPairs HumaDutNpcDeepLdIqLsuStage.
From Huma Require Import HumaDutNpcDeepLdIqRpIssued.
Module NpcDeepLdIqRpTarget.
Import NpcDeepLdIqRpLive NpcDeepLdKeep NpcDeepLdIqLsuPairs.
Lemma arrived init env s k i:
 DutTrace.legal init env s (S k) -> StqFastTypeQPlain.no_atomic s (S k) -> (0<k)%nat ->
 (14<=i<18)%nat -> valid (fst(s(S k))) i=true ->
 let q:=address (fst(s(S k))) i in 0<=q<64 /\ NpcDeepLdFlush.value_in (fst(s k)) q=2.
Proof.
 intros L N K I V. pose proof (DutEdge.previous _ _ _ _ L) as D.
 destruct (ExLoadMux.frame _ _ _ _ D) as (d&H&R).
 destruct (PipelineL1Unique.source _ _ _ _ i L I V) as (u&U&A&_&B).
 set (st:=fst(s k)) in *. set (q:=address (fst(s(S k))) i) in *.
 assert (Y: Z.testbit (word st 94450) q=true).
 { unfold q,address. rewrite (proj1 (NpcDeepLdIqLsuStage.registers _ _ _ _ _ L I)).
   rewrite (live _ _ _ _ _ L I) in V. exact (proj2 (andb_prop _ _ V)). }
 pose proof (proj1 (proj1 (NpcDeepLdIqLsuBack.guards _ _ _ _ L N) k ltac:(lia))) as G.
 assert (P:forall q,0<=q<64 -> state st q<>0 -> LdOwnerUpdate.allocated st q=false).
 { intros a T Z. destruct (LdOwnerUpdate.allocated st a) eqn:M;[|reflexivity].
   pose proof (G _ T M) as F. unfold NpcDeepLdState.busy in F. fold st in F.
   rewrite negb_false_iff,Z.eqb_eq in F. contradiction. }
 destruct (lt_dec u 4) as [J|J].
 - destruct (PipelineL1Unique.agu st _ J A) as [M E].
   pose proof (PipelineAgState.fresh _ _ _ _ _ L N K J M) as X. fold st in X.
   destruct (NpcDeepLdIqRpAg.accepted _ _ H _ J M) as [Q F].
   rewrite B,E in Y |- *. split;[exact Q|].
   exact (NpcDeepLdIqRpIssued.protected_row d st _ H R Q X F (P _ Q ltac:(lia))
     (NpcDeepLdIqRpIssued.survives _ _ _ H Q Y)).
 - destruct (PipelineL1Unique.rp st u ltac:(lia) A) as [M E].
   pose proof (proj1 (PipelineRpUnique.replay _ _ (u-4)%nat H ltac:(lia) M)) as T.
   pose proof (proj1 (NpcDeepLdIqRpResident.maintained _ _ _ _ D ltac:(intros a b W;apply N;lia) K) (u-4)%nat ltac:(lia) T) as Z.
   change (NpcDeepLdIqRpLive.live st (PipelineL1Unique.at_rp st (u-4)%nat)) in Z.
   destruct Z as [Q [X O]]. rewrite B,E in Y |- *. split;[exact Q|].
   exact (protected_row d st _ H R (conj Q (conj X O)) (P _ Q ltac:(lia))
     (NpcDeepLdIqRpIssued.survives _ _ _ H Q Y)).
Qed.
Theorem held init env s k i:
 DutTrace.legal init env s (S k) -> StqFastTypeQPlain.no_atomic s (S k) -> (0<k)%nat ->
 (14<=i<18)%nat -> valid (fst(s(S k))) i=true ->
 let q:=address (fst(s(S k))) i in 0<=q<64 /\ (state (fst(s(S k))) q=0 \/ state (fst(s(S k))) q=2).
Proof.
 intros L N K I V q. destruct (arrived _ _ _ _ _ L N K I V) as [Q B].
 split;[exact Q|]. destruct (NpcDeepLdState.busy (fst(s(S k))) q) eqn:A.
 - right. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
   unfold state. rewrite (proj2 (NpcDeepLdState.step _ _ _ _ q L Q A)).
   exact (eq_trans (NpcDeepLdFlush.forward _ _ H _ Q) B).
 - left. unfold NpcDeepLdState.busy in A. now rewrite negb_false_iff,Z.eqb_eq in A.
Qed.
Theorem pipe init env s k i:
 DutTrace.legal init env s (S k) -> StqFastTypeQPlain.no_atomic s (S k) -> (0<k)%nat ->
 (14<=i<18)%nat -> valid (fst(s(S k))) i=true -> MatchDecodeBus.powered (env k)=true ->
 state (fst(s(S k))) (address (fst(s(S k))) i)=2.
Proof.
 intros L N K I V P. destruct (arrived _ _ _ _ _ L N K I V) as [Q B].
 exact (eq_trans (update _ _ _ _ _ L Q P) B).
Qed.
End NpcDeepLdIqRpTarget.
