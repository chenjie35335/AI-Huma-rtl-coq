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
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutExDiv.

From Huma Require Import HumaDutPipelineWakeDivIssue HumaDutPipelineWakeForward HumaDutExDivSign.
From Huma Require Import HumaDutPipelineWakeInput HumaDutNpcDeepLdIqDeny.
From Huma Require Import HumaDutPipelineWakeForward HumaDutPipelineWakeRun HumaDutPipelineWakeDivAge
 HumaDutMatchDecodeBus.
From Huma Require Import HumaDutPipelineWakeComb HumaDutPipelineWakeDivDelay
 HumaDutStqFastTypeQBWakeWitness.
From Huma Require Import HumaDutPipelineWakeAdvance HumaDutStqFastTypeQBWakeBroadcast.
Module PipelineWakeDivResponse.
Import PipelineWakeInput ExDiv ExDivSign NpcDeepLdIqDeny PipelineWakeForward.
Definition intact st after b v :=
 if sel st (busy (lane b)) && snd (stored st b) && (snd (fst (stored st b))=?v) &&
   (word st (id (cnt (lane b)))=?1)
 then negb (sel st (kill (lane b)) || sel after (kill (lane b))) else true.
Definition guard st after i :=
 let v:=Bus.pick st 7 (StqFastTypeQBWakeBroadcast.tag (StqFastTypeQBWakeBroadcast.lane i)) in
 intact st after false v && intact st after true v.
Lemma forward init env s p k b r v :
 DutTrace.legal init env s (S k) -> k=(p+16)%nat ->
 PipelineWakeDivAge.history env s r k p (unit b) ->
 PipelineWakeDivIssue.dest (fst(s p)) (unit b)=v ->
 DutTrace.signal (env k) reset_n_id 1 1 ->
 intact (fst(s k)) (fst(s(S k))) b v=true ->
 StqFastTypeQBWakeWitness.hit_port (fst(s(S k))) v.
Proof.
 intros L T H V R G. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (PipelineWakeAdvance.start init env s p k b r P T H) as [A [D W]].
 pose proof (PipelineWakeAdvance.alive init env s p k b r P T H) as K.
 destruct H as [I [_ Steps]].
 pose proof (PipelineWakeRun.loop _ _ _ k (S p) b P ltac:(lia) A ltac:(intros t J;exact (proj1 (Steps t ltac:(lia)))) K) as [B [C M]].
 fold (PipelineWakeInput.result (fst(s(S p))) b) in M.
 unfold PipelineWakeDivDelay.count in C.
 assert (X:word (fst(s k)) (id (cnt (lane b)))=1) by lia.
 unfold intact in G. rewrite B,M,W,D,V,X,Z.eqb_refl in G.
 change (negb (sel (fst(s k)) (kill (lane b)) || sel (fst(s(S k))) (kill (lane b)))=true) in G.
 rewrite negb_true_iff,orb_false_iff in G. destruct G as [G J].
 assert (Y:MatchDecodeBus.powered (env k)=true) by (unfold MatchDecodeBus.powered,flag,word;unfold reset_n_id in R;rewrite (proj2 R);reflexivity).
 destruct (PipelineWakeForward.step _ _ _ _ b L Y) as [S0 [_ Adv]].
 destruct (Adv B G) as [Z [_ Q]].
 destruct (Q ltac:(unfold PipelineWakeDivDelay.count;lia)) as [B1 C1].
 rewrite Z,M in S0.
 destruct (Frame.at_edge _ _ _ _ L) as [d E].
 assert (Done:sel (fst(s(S k))) (done (lane b))=true).
 { rewrite (proj2 (PipelineWakeComb.control _ _ _ E (checked b))),B1,J,andb_true_l.
   apply Nat.eqb_eq. unfold PipelineWakeDivDelay.count in C1. lia. }
 pose proof (PipelineWakeForward.port _ _ b E Done ltac:(rewrite S0;exact W)) as Hit.
 rewrite S0,D,V in Hit. exact Hit.
Qed.
Theorem hit_port init env s k i v :
 DutTrace.legal init env s (S k) -> (0<k)%nat -> (i=6 \/ i=7)%nat ->
 DutTrace.signal (env k) reset_n_id 1 1 ->
 flag (fst(s k)) (id (StqFastTypeQBWakeBroadcast.live (StqFastTypeQBWakeBroadcast.lane i)))=true ->
 pick (fst(s k)) 7 (StqFastTypeQBWakeBroadcast.tag (StqFastTypeQBWakeBroadcast.lane i))=v ->
 guard (fst(s k)) (fst(s(S k))) i=true ->
 StqFastTypeQBWakeWitness.hit_port (fst(s(S k))) v.
Proof.
 intros L K I R F E G. destruct (PipelineWakeDivAge.issued _ _ _ _ i v (DutEdge.previous _ _ _ _ L) K I F E) as (p&u&r&H&V&T).
 unfold guard in G. rewrite E,andb_true_iff in G. destruct G as [A B].
 destruct (proj1 (proj1 (proj2 H))) as [->| ->].
 - exact (forward init env s p k false r v L T H V R A).
 - exact (forward init env s p k true r v L T H V R B).
Qed.
End PipelineWakeDivResponse.
