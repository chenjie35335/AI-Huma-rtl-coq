From Huma Require Import HumaDutCsrPathIqLoadMatch.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutWbRobRetained.
From Huma Require Import HumaDutStateNextProducer.

From Huma Require Import HumaDutStqFastTypeQBHeldOnceEdge.
From Huma Require Import HumaDutStqFastTypeQBHeldWaiting.
Import StqFastTypeQBHeldWaiting.

Import WbRobRetained StqFastTypeQBHeldOnceEdge StateNextProducer.
From Huma Require Import HumaDutStqFastTypeQBHeldSeedExclusive HumaDutStqFastTypeQBHeldSeedOwner
 HumaDutStqFastTypeQBHeldSeedIssue HumaDutStqFastTypeQBHeldTime HumaDutStqDataForward.
From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutNpcDeepLdIqAgPast HumaDutNpcDeepLdIqAgPressure
 HumaDutNpcDeepLdIqAgLock HumaDutStqFastTypeQBWakeFuture HumaDutWbRobEdge.
Module NpcDeepLdIqAgSettled.
Import StqFastTypeQBHeldTime StqDataForward.
Lemma later init env s t p u v n z m y :
 DutTrace.legal init env s t -> covers env s t -> (0<p<u /\ u<t)%nat -> v<>0 ->
 ready env s p t -> quiet s (S p) t v ->
 StateNextProducer.issued (fst(s p)) n v z -> StateNextProducer.issued (fst(s u)) m v y ->
 n=m /\ unallocated s p u m /\ mem_result (fst(s p)) m v z /\ mem_result (fst(s u)) m v y.
Proof.
 intros L C T NZ R Q B D.
 pose proof (StqFastTypeQBHeldSeedOwner.match_at _ _ _ _ p n v z L C ltac:(lia) NZ
   (CsrPathIqLoadMatch.memory _ _ _ _ p v L (proj1 C) ltac:(lia) NZ) B) as Y.
 pose proof (StqFastTypeQBHeldSeedOwner.match_at _ _ _ _ u m v y L C ltac:(lia) NZ
   (CsrPathIqLoadMatch.memory _ _ _ _ u v L (proj1 C) ltac:(lia) NZ) D) as V.
 destruct (StqFastTypeQBHeldSeedOwner.pair _ _ _ _ (S p) p u m n v L C ltac:(lia)
   (proj1 (R p ltac:(lia))) ltac:(intros j W;apply R;lia) Q Y V) as [-> Z0].
 rewrite Nat.min_l,Nat.max_r in Z0 by lia.
 split;[reflexivity|]. split;[exact Z0|]. destruct B as [B|B].
 - exfalso. pose proof (StqFastTypeQBHeldOnceEdge.cleared _ _ _ _ _ _ _ (prefix _ _ _ _ (S p) L ltac:(lia)) B (Z0 p ltac:(lia))) as A.
   unfold WbRobEdge.ready in A. rewrite (StqFastTypeQBWakeFuture.step _ _ _ _ u (S p) _ _ _ L C
      ltac:(lia) ltac:(intros j W;apply Z0;lia) D) in A. discriminate.
 - split;[exact B|]. destruct D as [D|D];[|exact D]. exfalso.
   refine (StqFastTypeQBHeldSeedExclusive.memory _ _ _ _ u p m v y z L C ltac:(lia) _ D B).
   now rewrite Nat.min_r,Nat.max_l by lia.
Qed.
Theorem miss init env s t p k v n z :
 DutTrace.legal init env s t -> covers env s t -> (0<p<k /\ k<t)%nat -> v<>0 ->
 ready env s p t -> quiet s (S p) t v ->
 StateNextProducer.issued (fst(s p)) n v z ->
 NpcDeepLdIqAgPressure.locked s k v t -> fast (fst(s k)) v=false.
Proof.
 intros L C T NZ R Q M K. apply not_true_iff_false. intro H.
 assert (Rk:ready env s k t) by (intros u U;apply R;lia).
 pose proof (NpcDeepLdIqAgLock.masked init env s t k v L (proj1 C) ltac:(lia) NZ Rk K
    (NpcDeepLdIqAgPast.excludes _ _ _ _ p k _ _ _ L C T NZ R Q M)) as P.
 destruct (StqFastTypeQBHeldSeedIssue.issue _ _ _ _ _ _ L (proj2 T) Rk P H) as (u&U&m&y&D).
 destruct (later _ _ _ _ p u v n z m y L C ltac:(lia) NZ R Q M (or_introl D)) as [-> [X [B _]]].
 refine (StqFastTypeQBHeldSeedExclusive.memory _ _ _ _ u p m v y z L C ltac:(lia) _ D B).
 now rewrite Nat.min_r,Nat.max_l by lia.
Qed.
End NpcDeepLdIqAgSettled.
