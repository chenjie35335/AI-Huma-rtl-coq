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
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutNpcDeepLdWindow HumaDutEdge.

From Huma Require Import HumaDutNpcDeepLdKeep HumaDutNpcDeepLdArmed HumaDutNpcDeepLdState
 HumaDutExLoadAgUpdate HumaDutStateNextProducer HumaDutWbRobRetained.

From Huma Require Import HumaDutNpcDeepLdIqLsuSpan HumaDutExLoadMux HumaDutNpcDeepLdResponse
 HumaDutNpcDeepLdFlush HumaDutNpcDeepLdFree.

From Huma Require Import HumaDutNpcDeepLdIqLsuSticky HumaDutNpcDeepLdIqLsuDefer
 HumaDutNpcDeepLdResponse.

From Huma Require Import HumaDutExLoadBank HumaDutNpcDeepLdIqLsuSecond HumaDutNpcDeepLdIqLsuResult HumaDutNpcDeepLdIqLsuOrder
 HumaDutNpcDeepLdIqLsuDataGate HumaDutNpcDeepLdIqLsuBank HumaDutNpcDeepLdIqLsuCapture
 HumaDutNpcDeepLdIqLsuClean HumaDutNpcDeepLdIqLsuFault.
Module NpcDeepLdIqLsuStableData.
Import NpcDeepLdWindow NpcDeepLdIqLsuSpan NpcDeepLdIqLsuSticky NpcDeepLdIqLsuDefer
 NpcDeepLdIqLsuDataGate NpcDeepLdKeep WbRobRetained StateNextProducer NpcDeepLdIqLsuClean
 NpcDeepLdIqLsuCapture.
Definition row:=NpcDeepLdIqLsuResult.value.
Definition clean st q:=vio st q=false /\ NpcDeepLdIqLsuFault.failed st q=false.
Lemma earlier init env s p u q:
 DutTrace.legal init env s u -> 0<=q<64 -> (p<=u)%nat ->
 (forall t,(p<=t<u)%nat -> pushed s q t=false) ->
 clean (fst(s u)) q -> forall t,(p<=t<=u)%nat -> clean (fst(s t)) q.
Proof.
 intros L Q T A B t I. induction u as [|u IH].
 - replace t with O by lia. exact B.
 - destruct (Nat.eq_dec t (S u)) as [->|D];[exact B|].
   refine (IH (DutEdge.previous _ _ _ _ L) ltac:(lia) (fun r R=>A r ltac:(lia)) _ ltac:(lia)).
   destruct B as [V F]. pose proof (A u ltac:(lia)) as P.
   split;[|exact (proj1 (NpcDeepLdIqLsuFault.step _ _ _ _ _ L Q P F))].
   rewrite (proj2 (step _ _ _ _ _ L Q P)) in V. unfold incoming_vio in V.
   exact (proj1 (proj1 (orb_false_iff _ _) V)).
Qed.
Lemma next init env s p q:
 DutTrace.legal init env s (S p) -> 0<=q<64 ->
 pushed s q p=false -> present s q (S p)=true ->
 ExLoadAgUpdate.accepted (fst(s p)) q=false ->
 ((ordinary (fst(s p)) q /\ writing (fst(s p)) q=false) \/
 (writing (fst(s p)) q=true /\ NpcDeepLdFree.deferred (fst(s p)) q=true)) ->
 clean (fst(s(S p))) q ->
 ordinary (fst(s(S p))) q /\ row (fst(s(S p))) q=stored (fst(s p)) q /\
 (writing (fst(s p)) q=false -> row (fst(s(S p))) q=row (fst(s p)) q).
Proof.
 intros L Q F Y A B [V T].
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 destruct (ExLoadMux.frame _ _ _ _ K) as (d&H&R).
 rewrite (proj2 (step _ _ _ _ _ L Q F)) in V.
 destruct (NpcDeepLdIqLsuOrder.wait d _ q H R Q B A V) as [G [P E]].
 assert (B0:valid (fst(s p)) q) by (unfold valid;tauto).
 pose proof (capture _ _ _ _ _ L Q F T B0) as Z.
 split.
 - assert (U:NpcDeepLdFlush.replay (fst(s p)) q=false).
   { destruct B as [[[B|B] _]|[B _]];[| |exact (replay _ _ _ _ _ K Q B)].
     all:destruct (NpcDeepLdFlush.replay _ _) eqn:W;[|reflexivity];
     pose proof (proj1 (NpcDeepLdFlush.replayed _ _ H _ Q W)) as J;unfold state in B;congruence. }
   pose proof (proj1 (NpcDeepLdState.step _ _ _ _ _ L Q Y)) as W.
   unfold ordinary. rewrite (NpcDeepLdArmed.step _ _ _ _ _ L Q W). unfold NpcDeepLdFlush.value_in.
   unfold pushed in F. rewrite U,(proj2 (proj2 (NpcDeepLdFlush.alive_reset _ _ H _ Q))),P,F.
   destruct (NpcDeepLdFlush.killed _ _) eqn:X;[|exact E].
   unfold present,NpcDeepLdState.busy in Y. change (negb (state (fst(s(S p))) q =?0)=true) in Y.
   rewrite (NpcDeepLdArmed.step _ _ _ _ _ L Q W) in Y. unfold NpcDeepLdFlush.value_in in Y.
   rewrite U,(proj2 (proj2 (NpcDeepLdFlush.alive_reset _ _ H _ Q))),P,X in Y. discriminate.
 - split;[exact Z|]. intro C. unfold row. rewrite Z. unfold stored. rewrite (G C).
   apply (proj1 (NpcDeepLdIqLsuBank.outputs _ _ _ H R Q B0)). destruct B as [[B _]|[B _]];congruence.
Qed.
Lemma conserved init env s p u q n:
 DutTrace.legal init env s u -> 0<=q<64 -> (p<u)%nat -> held s p u q n ->
 writing (fst(s p)) q=true -> (forall t,(p<t<u)%nat -> writing (fst(s t)) q=false) ->
 clean (fst(s u)) q ->
 forall t,(p<t<=u)%nat -> ordinary (fst(s t)) q /\ row (fst(s t)) q=stored (fst(s p)) q.
Proof.
 intros L Q T H W X V. pose proof (deferred _ _ _ _ _ _ _ L Q T H W) as D.
 destruct H as [A F]. pose proof (earlier _ _ _ p u q L Q ltac:(lia) F V) as C.
 intro t. induction t as [|t IH];[lia|]. intro J.
 pose proof (prefix _ _ _ _ (S t) L ltac:(lia)) as K.
 pose proof (next _ _ _ _ _ K Q (F t ltac:(lia)) (proj1 (A (S t) ltac:(lia)))
   (proj2 (proj2 (A t ltac:(lia))))) as U.
 destruct (Nat.eq_dec t p) as [->|E].
 - destruct (U (or_intror (conj W D)) (C (S p) ltac:(lia))) as [O [Z _]]. auto.
 - destruct (IH ltac:(lia)) as [O Z]. pose proof (X t ltac:(lia)) as B.
   destruct (U (or_introl (conj O B)) (C (S t) ltac:(lia))) as [O' [_ G]].
   split;[exact O'|]. now rewrite (G B),Z.
Qed.

Theorem repeated init env s h p u n a z y:
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> (p<u<h)%nat ->
 unallocated s p u n -> mem_result (fst(s p)) n a z -> mem_result (fst(s u)) n a y ->
 exists q,0<=q<64 /\ held s p u q n /\ lane (fst(s p)) q z /\ lane (fst(s u)) q y /\
 NpcDeepLdFree.deferred (fst(s p)) q=true /\ second (fst(s u)) q=true /\
 (forall t,(p<=t<=u)%nat -> NpcDeepLdIqLsuFault.failed (fst(s t)) q=false) /\
 (forall t,(p<=t<u)%nat -> (NpcDeepLdIqLsuFault.incoming (fst(s t)) q=?1)=false) /\
 row (fst(s(S p))) q=stored (fst(s p)) q /\
 (vio (fst(s u)) q=false ->
   state (fst(s u)) q=6 /\ ExLoadBank.read (fst(s u)) q=stored (fst(s p)) q /\
   forall t,(p<t<=u)%nat -> ordinary (fst(s t)) q /\ row (fst(s t)) q=stored (fst(s p)) q).
Proof.
 intros L N T G M M'.
 destruct (NpcDeepLdIqLsuSecond.unique _ _ _ _ _ _ _ _ _ _ L N T G M M') as
   (P&q&Q&H&W&W'&D&_&_&S0&No).
 pose proof (prefix _ _ _ _ u L ltac:(lia)) as K.
 destruct (proj1 H p ltac:(lia)) as (A&B&_).
 destruct (proj1 H u ltac:(lia)) as (A'&B'&_).
 destruct (recover _ _ _ _ _ _ _ _ _ L N ltac:(exact (Nat.lt_trans _ u _ (proj1 T) (proj2 T))) M Q A B) as [_ Z].
 destruct (recover _ _ _ _ _ _ _ _ _ L N (proj2 T) M' Q A' B') as [F Y].
 exists q. split;[exact Q|]. split;[exact H|]. split;[exact Z|]. split;[exact Y|].
 split;[exact D|]. split;[exact S0|].
 assert (Clear:forall t,(p<=t<=u)%nat -> NpcDeepLdIqLsuFault.failed (fst(s t)) q=false).
 { intro t. pose proof (proj2 H) as J. clear -K Q F J. induction u as [|u IH].
   - intro I. replace t with O by lia. exact F.
   - intro I. destruct (Nat.eq_dec t (S u)) as [->|E];[exact F|].
     exact (IH (DutEdge.previous _ _ _ _ K) (proj1 (NpcDeepLdIqLsuFault.step _ _ _ _ _ K Q
        (J u ltac:(lia)) F)) ltac:(intros v X;apply J;lia) ltac:(lia)). }
 split;[exact Clear|]. split.
 - intros t I. exact (proj2 (NpcDeepLdIqLsuFault.step _ _ _ _ _ (prefix _ _ _ _ (S t) K ltac:(lia)) Q
      (proj2 H t I) (Clear (S t) ltac:(lia)))).
 - split;[exact (capture _ _ _ _ _ (prefix _ _ _ _ (S p) K ltac:(lia)) Q
    (proj2 H p ltac:(lia)) (Clear (S p) ltac:(lia)) (or_intror W))|].
   intro V. pose proof (conserved _ _ _ _ _ _ _ K Q (proj1 T) H W No (conj V F)) as C.
   destruct (C u ltac:(lia)) as [O E]. destruct (ExLoadMux.frame _ _ _ _ K) as (d&I&R).
   split.
   + destruct O as [O|O];[exact O|]. pose proof (NpcDeepLdResponse.response d _ I _ Q W') as X.
     unfold NpcDeepLdResponse.returning in X. rewrite O in X. discriminate.
   + split;[|exact C]. rewrite (proj1 (NpcDeepLdIqLsuBank.outputs _ _ _ I R Q (or_introl O)) O). exact E.
Qed.
End NpcDeepLdIqLsuStableData.
