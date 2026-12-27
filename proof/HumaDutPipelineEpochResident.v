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
From Huma Require Import HumaDutEdge HumaDutReadZero.

Import Bus ReadZero.

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutExLoadMux.

From Huma Require Import HumaDutPipelineL1Bus HumaDutNpcDeepLdIqLsuStage HumaDutNpcDeepLdIqLsuPairs.

From Huma Require Import HumaDutPipelineL1Slots.

From Huma Require Import HumaDutPipelineL1Rank.
From Huma Require Import HumaDutLdOwnerUpdate.
From Huma Require Import HumaDutNpcDeepLdState.

From Huma Require Import HumaDutNpcDeepLdKeep HumaDutNpcDeepLdIqLsuBack.
From Huma Require Import HumaDutNpcDeepLdIqRpLive HumaDutPipelineRpUnique HumaDutPipelineAgState
 HumaDutPipelineL1Unique HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutNpcDeepLdIqRpResident HumaDutNpcDeepLdIqLsuPairs
 HumaDutNpcDeepLdIqLsuStage.

Module PipelineEpochResident.
Import NpcDeepLdIqLsuStage NpcDeepLdIqLsuPairs PipelineL1Slots PipelineL1Rank PipelineL1Unique.
Lemma source init env s j i : DutTrace.legal init env s (S j) ->
 (14<=i<18)%nat -> pick (fst(s j)) 1 (v (line1 i))=1 ->
 let st:=fst(s j) in exists u,(u<8)%nat /\ pick st 1 (active u)=1 /\ order st u=Z.of_nat i-14 /\
 index st i=word st (packet u).
Proof.
 intros L I V st. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (pins i I) as (Y&W&Expr&Live&Addr).
 pose proof (proj2 (PipelineL1Bus.eval d st (tree i) H Y)) as D. rewrite W,Expr in D.
 destruct (NpcDeepLdIqLsuStage.verified i I) as (_&_&_&_&[At _]&_).
 pose proof (ExLoadMux.write d st H (src (line1 i)) 86 _ At D) as Eq.
 change (StqWrite.cut (word st (id (src (line1 i)))) 85 1=1) in V.
 rewrite Eq, (PipelineL1Bus.slice d st (tree i) 85 1 _ H Y ltac:(lia) ltac:(lia) ltac:(lia) Live) in V.
 destruct (witness st (gs i) (fun u=>word st (packet u)) V) as (u&U&F&M).
 assert (Len:List.length (gs i)=8%nat).
 { assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) as [->|[->|[->| ->]]] by lia;reflexivity. }
 rewrite Len in U,F. destruct (slot _ _ _ u H I U F) as [G R].
 exists u. split;[exact U|]. split;[exact G|]. split;[exact R|].
 change (StqWrite.cut (word st (id (src (line1 i)))) 77 6=word st (packet u)).
 rewrite Eq. exact (eq_trans (PipelineL1Bus.slice d st (tree i) 77 6 _ H Y ltac:(lia) ltac:(lia) ltac:(lia) Addr) M).
Qed.

Import NpcDeepLdKeep.
Lemma occupied init env s k i :
 DutTrace.legal init env s (S k) -> StqFastTypeQPlain.no_atomic s (S k) -> (0<k)%nat ->
 (14<=i<18)%nat -> pick (fst(s k)) 1 (v (line1 i))=1 ->
 let st:=fst(s k) in let q:=index st i in state st q=1 \/ state st q=2.
Proof.
 intros L N K I V. pose proof (DutEdge.previous _ _ _ _ L) as D.
 destruct (ExLoadMux.frame _ _ _ _ D) as (d&H&R).
 destruct (source _ _ _ _ i L I V) as (u&U&A&_&B).
 intros st q. unfold q,st. rewrite B.
 destruct (lt_dec u 4) as [J|J].
 - destruct (PipelineL1Unique.agu st _ J A) as [M E].
   fold st. rewrite E. left. exact (PipelineAgState.fresh _ _ _ _ _ L N K J M).
 - destruct (PipelineL1Unique.rp st u ltac:(lia) A) as [M E].
   pose proof (proj1 (PipelineRpUnique.replay _ _ (u-4)%nat H ltac:(lia) M)) as T.
   pose proof (proj1 (NpcDeepLdIqRpResident.maintained _ _ _ _ D ltac:(intros a b W;apply N;lia) K) (u-4)%nat ltac:(lia) T) as Z.
   change (NpcDeepLdIqRpLive.live st (PipelineL1Unique.at_rp st (u-4)%nat)) in Z.
   fold st. rewrite E. right. exact (proj1 (proj2 Z)).
Qed.
Lemma disjoint init env s k q :
 DutTrace.legal init env s (S k) -> StqFastTypeQPlain.no_atomic s (S k) -> (0<k)%nat -> 0<=q<64 ->
 (exists i,(14<=i<18)%nat /\ pick (fst(s k)) 1 (v (line1 i))=1 /\ pick (fst(s k)) 6 (entry (line1 i))=q) ->
 LdOwnerUpdate.allocated (fst(s k)) q=false.
Proof.
 intros L N K Q (i&I&V&B).
 pose proof (occupied _ _ _ _ _ L N K I V) as P. unfold index in P. rewrite B in P.
 destruct (LdOwnerUpdate.allocated (fst(s k)) q) eqn:M;[|reflexivity].
 pose proof (proj1 (proj1 (NpcDeepLdIqLsuBack.guards _ _ _ _ L N) k ltac:(lia)) q Q M) as F.
 unfold NpcDeepLdState.busy in F. rewrite negb_false_iff,Z.eqb_eq in F. unfold state in P. lia.
Qed.
End PipelineEpochResident.
