From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutLdOwnerUpdate.

From Huma Require Import HumaDutNpcDeepLdFlush.

From Huma Require Import HumaDutStqFastTypeQBNoKill HumaDutNpcDeepLdProtect HumaDutRobDoneOffers
 HumaDutNpcDeepLdIqSources.

From Huma Require Import HumaDutStqFastTypeQBAlive HumaDutStqFastTypeQBValid HumaDutRobDoneEnqueue.
Module PipelineWriteFlush.
Theorem steady init env s j i:
 DutTrace.legal init env s (S(S j)) ->
 RobEnqueue.active (fst(s(S(S j)))) i ->
 StqFastTypeQBNoKill.steady (fst(s j)).
Proof.
 intros L [I V]. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj1 (proj1 (RobOffers.eligible _ _ H _ I V))) as A.
 pose proof (proj2 (StqFastTypeQBValid.offered_before _ _ _ _ _ L I A)) as P.
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 destruct (MatchDecodeBus.take_rename (fst(s(S j)))) in P.
 - destruct (StqFastTypeQBAlive.prior _ _ _ _ _ K I P) as (_&F&M&_). exact (conj F M).
 - exact (StqFastTypeQBNoKill.clear_path _ _ _ _ _ K I P).
Qed.
Theorem quiet init env s j q : DutTrace.legal init env s (S(S j)) -> 0<=q<64 ->
 LdOwnerUpdate.allocated (fst(s(S(S j)))) q=true -> NpcDeepLdFlush.killed (fst(s j)) q=false.
Proof.
 intros L Q V. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (NpcDeepLdIqSources.allocated _ _ H _ Q V) as (m&[M _]&_).
 destruct (steady _ _ _ _ m L M) as [F G].
 pose proof (DutEdge.previous _ _ _ _ (DutEdge.previous _ _ _ _ L)) as K.
 destruct (Frame.at_edge _ _ _ _ K) as [e J].
 apply (NpcDeepLdProtect.safe _ _ J _ Q F). intros U. congruence.
Qed.
End PipelineWriteFlush.
