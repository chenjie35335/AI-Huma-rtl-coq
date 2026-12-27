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

From Huma Require Import HumaDutStqFastTypeQBHeldWaiting.
Import StqFastTypeQBHeldWaiting.

From Huma Require Import HumaDutStqFastTypeQBHeldTime.

Import StqFastTypeQBHeldTime.

From Huma Require Import HumaDutStqFastTypeQBWakeStart.

From Huma Require Import HumaDutStqFastTypeQBWakeIssue HumaDutWbRobRetained.

From Huma Require Import HumaDutNpcDeepLdIqAgLock HumaDutNpcDeepLdIqAgPressure.
From Huma Require Import HumaDutNpcDeepLdIqAgLive HumaDutNpcDeepLdIqAgConflict
 HumaDutNpcDeepLdIqBusyNoIssue HumaDutStqFastGate HumaDutStqDataMerge
 HumaDutStqFastTypeQBHeldOnceEdge HumaDutStqFastTypeQBWakePending HumaDutPipelineJoint.
Module PipelineHeldAg.
Import StqFastTypeQBWakeStart WbRobRetained NpcDeepLdIqAgPressure.
Lemma back init env s t k v n a :
 DutTrace.legal init env s t -> covers env s t -> (a<=k<t)%nat ->
 StqFastTypeQBHeldOnceEdge.quiet s a t v -> owner s k v n ->
 forall r,(a<=r<=k)%nat -> owner s r v n.
Proof.
 intros L C T Q O r R. destruct t;[lia|].
 induction (proj2 R) as [|k W IH];[exact O|].
 assert (Y:owner s k v n).
 { refine (earlier init env s t k v n L (proj1 C) ltac:(lia) O _).
   apply not_true_iff_false. intro X.
   exact (Q k ltac:(lia) n (proj1 (proj1 O)) X (proj2 (proj1 O))). }
 exact (IH ltac:(lia) Y ltac:(lia)).
Qed.
Lemma tagged init env s t k v i :
 DutTrace.legal init env s t -> covers env s t -> (0<k<t)%nat -> 0<v<128 ->
 (12<=i<16)%nat -> StqDataMerge.hit (fst(s k)) v (StqFastGate.feed i)=true ->
 exists n,owner s k v n.
Proof.
 intros L C T V I H.
 pose proof (prefix _ _ _ _ (S k) L ltac:(lia)) as K.
 destruct (NpcDeepLdIqAgLive.owner init env s k i v K
   (PipelineJoint.plain s t (S k) (proj1 C) ltac:(lia)) I H (proj1 T)) as (q&n&A&_&B&E&Y&G).
 exists n. split;[split;[split;[exact Y|rewrite G;lia]|exact G]|].
 apply not_false_iff_true. exact (StqFastTypeQBWakePending.pending _ _ _ _ _ _ K
    (PipelineJoint.plain s t k (proj1 C) ltac:(lia)) (proj1 T) A B E).
Qed.
Lemma impossible init env s t k v n i p :
 DutTrace.legal init env s t -> covers env s t -> (0<p<k /\ k<t)%nat -> 0<v<128 ->
 (12<=i<16)%nat -> StqDataMerge.hit (fst(s k)) v (StqFastGate.feed i)=true ->
 locked s k v t -> ready env s (S p) t ->
 (forall r,(p<r<=k)%nat -> owner s r v n) ->
 hit_port (fst(s(S p))) v -> ((S p<k)%nat -> NpcDeepLdIqAgLock.hold s (S p) v) -> False.
Proof.
 intros L C T V I H K R O P W.
 destruct (Nat.eq_dec (S p) k) as [<-|B].
 { rewrite (disjoint init env s t (S p) v L (proj1 C) ltac:(lia) ltac:(lia) R K P i I) in H. discriminate. }
 assert (Y:locked s (S p) v t).
 { intros j J X D. split;[lia|exact (NpcDeepLdIqAgLock.full init env s t (S p) v L (proj1 C) ltac:(lia) (W ltac:(lia)) j J X D)]. }
 pose proof (NpcDeepLdIqAgLock.pressure init env s t (S p) v L (proj1 C)
    ltac:(lia) ltac:(lia) R Y (fun _=>P)) as Z.
 destruct (StqFastTypeQBWakeIssue.issue init env s (S p) v t L ltac:(lia) R Z
   (NpcDeepLdIqAgLock.hit _ _ P)) as (u&U&_&m&z&A).
 destruct (Nat.eq_dec u k) as [->|D].
 - rewrite (NpcDeepLdIqAgConflict.excludes _ _ _ k i v m z
     (prefix _ _ _ _ (S k) L ltac:(lia)) (PipelineJoint.plain s t (S k) (proj1 C) ltac:(lia))
     ltac:(lia) (or_introl A) I) in H. discriminate.
 - exact (NpcDeepLdIqBusyNoIssue.none init env s t u v n L C ltac:(lia)
      (proj1 (R u ltac:(lia))) (O u ltac:(lia)) (proj2 (O (S u) ltac:(lia))) m z A).
Qed.
End PipelineHeldAg.
