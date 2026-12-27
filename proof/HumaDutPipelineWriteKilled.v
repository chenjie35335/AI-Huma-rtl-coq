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

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutLdOwnerUpdate.
From Huma Require Import HumaDutNpcDeepLdState HumaDutNpcDeepLdFlush.

From Huma Require Import HumaDutPipelineWriteState HumaDutPipelineWriteDc HumaDutNpcDeepLdKeep
 HumaDutStqFastTypeQPlain HumaDutLdOwnerUpdate HumaDutWbRobRetained.
Import NpcDeepLdState NpcDeepLdKeep PipelineWriteState PipelineWriteDc.
From Huma Require Import HumaDutNpcDeepLdIqRpLive HumaDutNpcDeepLdIqLsuBack
 HumaDutPipelineWriteWindow HumaDutMatchDecodeBus.
Module PipelineWriteKilled.
Import PipelineWriteWindow.
Section Steps.
Variables (init:State) (env:nat->State) (s:nat->IFF) (h:nat).
Hypotheses (L:DutTrace.legal init env s h) (N:StqFastTypeQPlain.no_atomic s h).
Lemma forward k q: (0<k<h)%nat -> 0<=q<64 -> selected (fst(s k)) q ->
 ~interrupt (fst(s k)) q -> NpcDeepLdFlush.killed (fst(s k)) q=false ->
 MatchDecodeBus.powered (env k)=true -> state (fst(s(S k))) q=3.
Proof.
 intros K Q A B G M.
 pose proof (WbRobRetained.prefix _ _ _ _ (S k) L ltac:(lia)) as J.
 rewrite (NpcDeepLdIqRpLive.update _ _ _ _ _ J Q M),
   (waiting _ _ _ _ L N k q K Q A B),G. reflexivity.
Qed.
End Steps.
Theorem forced init env s h k t q:
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h ->
 (0<k<=t /\ t<h)%nat -> 0<=q<64 -> state (fst(s k)) q=2 -> command (fst(s k)) q ->
 (forall u,(k<=u<t)%nat -> ~interrupt (fst(s u)) q) ->
 LdOwnerUpdate.allocated (fst(s t)) q=true ->
 exists u,(k<=u<t)%nat /\ (NpcDeepLdFlush.killed (fst(s u)) q=true \/ MatchDecodeBus.powered (env u)=false).
Proof.
 intros L N T Q F C B A.
 assert (W:forall p,(k<=p<=t)%nat ->
  (exists u,(k<=u<p)%nat /\ (NpcDeepLdFlush.killed (fst(s u)) q=true \/ MatchDecodeBus.powered (env u)=false)) \/
  selected (fst(s p)) q).
 { induction p as [|p IH];intro J;[lia|].
   destruct (Nat.eq_dec k (S p)) as [E|E].
   - subst k. right. right. exact (conj F C).
   - destruct (IH ltac:(lia)) as [(u&U&Y)|D].
     + left. exists u. split;[lia|exact Y].
     + destruct (NpcDeepLdFlush.killed (fst(s p)) q) eqn:G.
       * left. exists p. split;[lia|left;exact G].
       * destruct (MatchDecodeBus.powered (env p)) eqn:M.
         -- right. left. exact (forward _ _ _ _ L N p q ltac:(lia) Q D (B p ltac:(lia)) G M).
         -- left. exists p. split;[lia|right;exact M]. }
 destruct (W t ltac:(lia)) as [X|X];[exact X|].
 pose proof (proj1 (proj1 (NpcDeepLdIqLsuBack.guards _ _ _ _ L N) t ltac:(lia)) q Q A) as Z.
 unfold busy in Z. rewrite negb_false_iff,Z.eqb_eq in Z.
 destruct X as [X|[X _]];unfold state in X;lia.
Qed.
End PipelineWriteKilled.
