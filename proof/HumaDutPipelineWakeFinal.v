From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutExDiv.
From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutPipelineWakeDivIssue HumaDutPipelineWakeForward HumaDutExDivSign.
From Huma Require Import HumaDutPipelineWakeInput HumaDutNpcDeepLdIqDeny.
From Huma Require Import HumaDutPipelineWakeForward HumaDutPipelineWakeDivAge.
From Huma Require Import HumaDutStqFastTypeQBWakeWitness.
From Huma Require Import HumaDutStqFastTypeQBWakeBroadcast HumaDutStqFastTypeQPlain
 HumaDutCsrPathIqPairSource HumaDutStqFastTypeQBWakeStart HumaDutPipelineJoint.
From Huma Require Import HumaDutPipelineWakeDivResponse HumaDutRobDoneOrigin HumaDutStateNextLocal.
From Huma Require Import HumaDutPipelineWakeLast.
Module PipelineWakeFinal.
Import PipelineWakeInput ExDiv ExDivSign NpcDeepLdIqDeny WbRobRetained PipelineWakeForward.
Definition late st after b v :=
 if sel st (busy (lane b)) && snd (stored st b) && (snd (fst (stored st b))=?v) &&
   (word st (id (cnt (lane b)))=?1)
 then negb (sel after (kill (lane b))) else true.
Definition safe (s:nat->IFF) k n v :=
 StateNextLocal.in_window (fst(s(S(S k)))) n \/
 late (fst(s k)) (fst(s(S k))) false v && late (fst(s k)) (fst(s(S k))) true v=true.
Lemma choose s k n v : {safe s k n v}+{~safe s k n v}.
Proof.
 unfold safe,StateNextLocal.in_window.
 match goal with |- context [?x < ?y] => destruct (Z_lt_dec x y) end;[left;auto|].
 destruct (late (fst(s k)) (fst(s(S k))) false v && late (fst(s k)) (fst(s(S k))) true v);[left;auto|right;intros [X|X];contradiction||discriminate].
Qed.
Lemma forward init env s p k b r v n :
 DutTrace.legal init env s (S(S k)) -> StqFastTypeQPlain.no_atomic s (S(S k)) ->
 k=(p+16)%nat -> PipelineWakeDivAge.history env s r k p (unit b) ->
 PipelineWakeDivIssue.dest (fst(s p)) (unit b)=v -> StqFastTypeQBWakeStart.owner s (S k) v n ->
 DutTrace.signal (env (S k)) reset_n_id 1 1 -> flag (fst(s(S k))) 89879=false ->
 safe s k n v -> StqFastTypeQBWakeWitness.hit_port (fst(s(S k))) v.
Proof.
 intros L N T H V A R F G.
 destruct (PipelineWakeLast.protected _ _ _ _ _ _ _ _ _ L N T H V A R F) as [K J].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (CsrPathIqPairSource.active env _ _ _ (proj1 (proj1 A))) as H0.
 destruct (RobOrigin.back _ _ _ _ _ P (proj1 H0)) as [Y _].
 refine (PipelineWakeDivResponse.forward _ _ _ _ _ _ _ _ P T H V Y _).
 unfold PipelineWakeDivResponse.intact. rewrite K,orb_false_l.
 destruct G as [W|G].
 - rewrite (J W). destruct (_ && _);reflexivity.
 - apply andb_prop in G as [G0 G1]. destruct b;[exact G1|exact G0].
Qed.
Theorem hit_port init env s t k n i v :
 DutTrace.legal init env s t -> StqFastTypeQPlain.no_atomic s t ->
 (0<k /\ S k<t)%nat -> (i=6 \/ i=7)%nat ->
 flag (fst(s k)) (id (StqFastTypeQBWakeBroadcast.live (StqFastTypeQBWakeBroadcast.lane i)))=true ->
 pick (fst(s k)) 7 (StqFastTypeQBWakeBroadcast.tag (StqFastTypeQBWakeBroadcast.lane i))=v ->
 StqFastTypeQBWakeStart.owner s (S k) v n ->
 DutTrace.signal (env (S k)) reset_n_id 1 1 -> flag (fst(s(S k))) 89879=false ->
 safe s k n v -> StqFastTypeQBWakeWitness.hit_port (fst(s(S k))) v.
Proof.
 intros L N K I F E A R C G.
 pose proof (prefix _ _ _ _ (S(S k)) L ltac:(lia)) as P.
 pose proof (PipelineJoint.plain s t (S(S k)) N ltac:(lia)) as B.
 destruct (PipelineWakeDivAge.issued _ _ _ k i v (prefix _ _ _ _ k L ltac:(lia)) (proj1 K) I F E) as (p&u&r&H&V&T).
 destruct (proj1 (proj1 (proj2 H))) as [->| ->].
 - exact (forward init env s p k false r v n P B T H V A R C G).
 - exact (forward init env s p k true r v n P B T H V A R C G).
Qed.
End PipelineWakeFinal.
