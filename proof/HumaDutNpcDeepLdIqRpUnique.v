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

From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutNpcDeepLdKeep HumaDutPipelineRpFlops.
From Huma Require Import HumaDutPipelineRpUnique HumaDutPipelineAgState HumaDutPipelineL1Unique
 HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutNpcDeepLdIqRpResident HumaDutPipelineAgUnique HumaDutNpcDeepLdIqLsuPairs.
Module NpcDeepLdIqRpUnique.
Import NpcDeepLdIqRpResident PipelineRpFlops PipelineRpUnique NpcDeepLdKeep NpcDeepLdIqLsuPairs.
Lemma excludes init env s k:
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k -> (0<k)%nat ->
 PipelineL1Unique.distinct (fst(s k)).
Proof.
 intros L N K. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj2 (maintained _ _ _ _ L N K)) as A.
 intros i l I J Ne X Y Eq. exact (Ne (A i l I J (proj1 (replay _ _ _ H I X)) (proj1 (replay _ _ _ H J Y)) Eq)).
Qed.
Lemma cross init env s k:
 DutTrace.legal init env s (S k) -> StqFastTypeQPlain.no_atomic s (S k) -> (0<k)%nat ->
 PipelineL1Unique.cross (fst(s k)).
Proof.
 intros L N K i l I J A B E.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 pose proof (PipelineAgState.fresh _ _ _ _ _ L N K I A) as X.
 rewrite E in X.
 pose proof (position _ _ _ _ P ltac:(intros a u U;apply N;lia) K l J (proj1 (replay _ _ _ H J B))) as Y.
 change (state (fst(s k)) (posn (fst(s k)) l)=1) in X. congruence.
Qed.
Theorem direct init env s k i:
 DutTrace.legal init env s (S k) -> StqFastTypeQPlain.no_atomic s (S k) -> (0<k)%nat ->
 (14<=i<18)%nat -> valid (fst(s(S k))) i=true -> ~duplicate (fst(s(S k))) i.
Proof.
 intros L N K I V. exact (PipelineL1Unique.unique _ _ _ _ _ L I V
  (PipelineAgUnique.separated _ _ _ _ L N K)
  (excludes _ _ _ _ (DutEdge.previous _ _ _ _ L) ltac:(intros a u U;apply N;lia) K)
  (cross _ _ _ _ L N K)).
Qed.
End NpcDeepLdIqRpUnique.
