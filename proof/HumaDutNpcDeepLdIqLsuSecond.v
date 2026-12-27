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

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutNpcDeepLdWindow HumaDutEdge.

From Huma Require Import HumaDutNpcDeepLdKeep HumaDutNpcDeepLdArmed HumaDutNpcDeepLdState
 HumaDutExLoadAgUpdate HumaDutStateNextProducer HumaDutWbRobRetained.

From Huma Require Import HumaDutNpcDeepLdIqLsuSpan HumaDutExLoadMux HumaDutNpcDeepLdResponse
 HumaDutNpcDeepLdFlush HumaDutNpcDeepLdFree.

From Huma Require Import HumaDutNpcDeepLdIqLsuSticky HumaDutNpcDeepLdIqLsuDefer
 HumaDutNpcDeepLdIqLsuOnce HumaDutNpcDeepLdIqLsuWait HumaDutNpcDeepLdResponse.
Module NpcDeepLdIqLsuSecond.
Import NpcDeepLdWindow NpcDeepLdIqLsuSpan NpcDeepLdIqLsuSticky NpcDeepLdIqLsuDefer NpcDeepLdKeep
 WbRobRetained StateNextProducer.
Lemma progress init env s p q:
 DutTrace.legal init env s (S p) -> 0<=q<64 ->
 pushed s q p=false -> present s q (S p)=true ->
 ExLoadAgUpdate.accepted (fst(s p)) q=false ->
 (state (fst(s p)) q=10 \/ writing (fst(s p)) q=true /\ NpcDeepLdFree.deferred (fst(s p)) q=true) ->
 second (fst(s(S p))) q=true \/ state (fst(s(S p))) q=10.
Proof.
 intros L Q F Y A B.
 rewrite (proj1 (step _ _ _ _ _ L Q F)).
 destruct (incoming_second _ _) eqn:D;[left;reflexivity|]. right.
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 destruct (ExLoadMux.frame _ _ _ _ K) as (d&H&R).
 destruct (NpcDeepLdIqLsuWait.wait d _ q H R Q B A D) as [P E].
 assert (U:NpcDeepLdFlush.replay (fst(s p)) q=false).
 { destruct B as [B|[B _]];[|exact (replay _ _ _ _ _ K Q B)].
   destruct (NpcDeepLdFlush.replay _ _) eqn:V;[|reflexivity].
   pose proof (proj1 (NpcDeepLdFlush.replayed _ _ H _ Q V)) as Z. unfold state in B. congruence. }
 pose proof (proj1 (NpcDeepLdState.step _ _ _ _ _ L Q Y)) as W.
 rewrite (NpcDeepLdArmed.step _ _ _ _ _ L Q W). unfold NpcDeepLdFlush.value_in.
 unfold pushed in F. rewrite U,(proj2 (proj2 (NpcDeepLdFlush.alive_reset _ _ H _ Q))),P,F,E.
 destruct (NpcDeepLdFlush.killed _ _) eqn:X;[|reflexivity].
 unfold present,NpcDeepLdState.busy in Y. change (negb (state (fst(s(S p))) q =?0)=true) in Y.
 rewrite (NpcDeepLdArmed.step _ _ _ _ _ L Q W) in Y. unfold NpcDeepLdFlush.value_in in Y.
 rewrite U,(proj2 (proj2 (NpcDeepLdFlush.alive_reset _ _ H _ Q))),P,X in Y. discriminate.
Qed.
Lemma pending init env s p u q n :
 DutTrace.legal init env s u -> 0<=q<64 -> (p<u)%nat -> held s p u q n ->
 writing (fst(s p)) q=true ->
 forall t,(p<t<=u)%nat -> second (fst(s t)) q=true \/ state (fst(s t)) q=10.
Proof.
 intros L Q T H W. pose proof (deferred _ _ _ _ _ _ _ L Q T H W) as B.
 destruct H as [A F]. intro t. induction t as [|t IH];[lia|]. intro J.
 pose proof (prefix _ _ _ _ (S t) L ltac:(lia)) as K.
 pose proof (progress _ _ _ _ _ K Q (F t ltac:(lia)) (proj1 (A (S t) ltac:(lia)))
   (proj2 (proj2 (A t ltac:(lia))))) as V.
 destruct (Nat.eq_dec t p) as [->|Y];[apply V;auto|].
 destruct (IH ltac:(lia)) as [D|D];[|apply V;auto].
 left. rewrite (proj1 (step _ _ _ _ _ K Q (F t ltac:(lia)))).
 unfold incoming_second. rewrite D. reflexivity.
Qed.
Lemma triggered init env s p u q n :
 DutTrace.legal init env s u -> 0<=q<64 -> (p<u)%nat -> held s p u q n ->
 writing (fst(s p)) q=true -> forall t,(p<t<=u)%nat ->
 writing (fst(s t)) q=true -> second (fst(s t)) q=true /\ NpcDeepLdFree.deferred (fst(s t)) q=false.
Proof.
 intros L Q T B W t I W'.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ t L ltac:(lia))) as [d H].
 destruct (pending _ _ _ _ _ _ _ L Q T B W _ I) as [X|X].
 - split;[exact X|exact (NpcDeepLdIqLsuOnce.once _ _ _ H Q X)].
 - pose proof (NpcDeepLdResponse.response d _ H _ Q W') as J.
   unfold NpcDeepLdResponse.returning in J. rewrite X in J. discriminate.
Qed.
Theorem unique init env s h p u n a z y :
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> (p<u<h)%nat ->
 unallocated s p u n -> mem_result (fst(s p)) n a z -> mem_result (fst(s u)) n a y ->
 (0<p)%nat /\ exists q,0<=q<64 /\ held s p u q n /\
 writing (fst(s p)) q=true /\ writing (fst(s u)) q=true /\
 NpcDeepLdFree.deferred (fst(s p)) q=true /\ second (fst(s p)) q=false /\
 NpcDeepLdFree.deferred (fst(s u)) q=false /\ second (fst(s u)) q=true /\
 forall t,(p<t<u)%nat -> writing (fst(s t)) q=false.
Proof.
 intros L N T G M M'.
 destruct (NpcDeepLdIqLsuDefer.repeated _ _ _ _ _ _ _ _ _ _ L N T G M M') as (P&q&Q&B&W&W'&_&_&D).
 pose proof (prefix _ _ _ _ u L ltac:(lia)) as K.
 pose proof (triggered _ _ _ _ _ _ _ K Q (proj1 T) B W) as V.
 destruct (V u ltac:(lia) W') as [S0 S1].
 split;[exact P|]. exists q. split;[exact Q|]. split;[exact B|]. split;[exact W|]. split;[exact W'|].
 split;[exact D|]. split.
 - destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ p K ltac:(lia))) as [d H].
   destruct (second (fst(s p)) q) eqn:X;[|reflexivity].
   rewrite (NpcDeepLdIqLsuOnce.once _ _ _ H Q X) in D. discriminate.
 - split;[exact S1|]. split;[exact S0|]. intros t I.
   destruct (writing (fst(s t)) q) eqn:X;[|reflexivity].
   assert (B':held s t u q n).
   { split;intros r R;[apply (proj1 B)|apply (proj2 B)];lia. }
   pose proof (deferred _ _ _ _ _ _ _ K Q (proj2 I) B' X) as Z0.
   rewrite (proj2 (V t ltac:(lia) X)) in Z0. discriminate.
Qed.
End NpcDeepLdIqLsuSecond.
