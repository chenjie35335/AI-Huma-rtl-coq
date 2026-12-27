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
 HumaDutStqFastTypeQBHeldTime HumaDutStqDataForward.
From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutEdge HumaDutArbProducer HumaDutArbIssue HumaDutArbResults
 HumaDutArbReplay HumaDutExLoadFinal HumaDutExLoadPaths HumaDutExLoadReplay
 HumaDutCsrPathIqPairUnique HumaDutCsrPathIqPairSource HumaDutStqDataProducer HumaDutStqFastHistory
 HumaDutStqDataVersion HumaDutNpcDeepLdIqNetworks HumaDutNpcDeepLdIqVersion HumaDutLoadCore
 HumaDutWbRobNonzero HumaDutPriority HumaDutRobDonePhysical HumaDutStqFastTypeQPlain
 HumaDutPipelineJoint HumaDutPipelinePending HumaDutWbRobCommit.
From Huma Require Import HumaDutNpcDeepLdIqAgSettled HumaDutNpcDeepLdIqFetch HumaDutStqFastGate.
From Huma Require Import HumaDutNpcDeepLdIqAluPast.
From Huma Require Import HumaDutNpcDeepLdIqLsuClaims HumaDutNpcDeepLdIqLsuGate HumaDutWbRobEdge HumaDutWbRobLoadFire HumaDutStqFastTypeQBWakeFuture HumaDutReadZero HumaDutExLoadResponse HumaDutExLoadPackets HumaDutBus.
From Huma Require Import HumaDutNpcDeepLdIqLsuPins HumaDutNpcDeepLdIqLsuWake HumaDutStqFastTypeQBWakeBroadcast.
From Huma Require Import HumaDutNpcDeepLdIqLsuCross.
From Huma Require Import HumaDutNpcDeepLdIqLsuSecond HumaDutNpcDeepLdIqLsuSticky
 HumaDutNpcDeepLdIqLsuSpan HumaDutNpcDeepLdFree HumaDutNpcDeepLdKeep
 HumaDutNpcDeepLdIqLsuStable HumaDutNpcDeepLdIqLsuPriority HumaDutNpcDeepLdIqLsuStableData
 HumaDutNpcDeepLdIqLsuFault.
Module PipelineIntegerReplay.
Import StqFastTypeQBHeldTime StqDataForward ArbReplay StqDataVersion LoadLogic.
Definition merged (s:nat->IFF) t v:=fold_right Z.lor 0 (ArbResults.results (fst(s t)) v).
Definition changed (s:nat->IFF) p k h n v :=
 exists u q,(k<=u<h)%nat /\ 0<=q<64 /\
 unallocated s p u n /\ NpcDeepLdIqLsuSpan.held s p u q n /\
 NpcDeepLdKeep.writing (fst(s p)) q=true /\ NpcDeepLdKeep.writing (fst(s u)) q=true /\
 NpcDeepLdFree.deferred (fst(s p)) q=true /\ NpcDeepLdIqLsuSticky.second (fst(s p)) q=false /\
 NpcDeepLdFree.deferred (fst(s u)) q=false /\ NpcDeepLdIqLsuSticky.second (fst(s u)) q=true /\
 (forall t,(p<t<u)%nat -> ArbResults.results (fst(s t)) v=[]) /\
 (forall t,(u<t<h)%nat -> ArbResults.results (fst(s t)) v=[]) /\
 NpcDeepLdIqNetworks.read (fst(s k)) v=merged s p v /\
 ArbReplay.replay s v h=merged s u v /\ merged s p v<>merged s u v.
Lemma last s k h v:
 (k<=h)%nat -> StqFastHistory.active s k h ->
 ArbReplay.replay s v k<>ArbReplay.replay s v h ->
 exists u y,(k<=u<h)%nat /\ In y (ArbResults.results (fst(s u)) v) /\
 ArbReplay.replay s v h=merged s u v /\
 forall t,(u<t<h)%nat -> ArbResults.results (fst(s t)) v=[].
Proof.
 induction h as [|h IH];intros T A F.
 - assert (k=O) by lia. subst k. contradiction.
 - destruct (Nat.eq_dec k (S h)) as [->|K];[contradiction|].
   cbn [ArbReplay.replay] in F |- *. unfold advance in F |- *. rewrite (A (S h) ltac:(lia)) in F |- *.
   destruct (ArbResults.results (fst(s h)) v) as [|y ys] eqn:W.
   + destruct (IH ltac:(lia) ltac:(intros u U;apply A;lia) F) as (u&x&U&B&R&Q).
     exists u,x. split;[lia|]. refine (conj B (conj R _)).
     intros t D. destruct (Nat.eq_dec t h) as [->|Ne];[exact W|apply Q;lia].
   + exists h,y. split;[lia|]. split;[rewrite W;now left|]. split;[unfold merged;now rewrite W|intros;lia].
Qed.
Lemma first s p k v z:
 (p<k)%nat -> StqFastHistory.active s p k -> In z (ArbResults.results (fst(s p)) v) ->
 (forall t,(p<t<k)%nat -> ArbResults.results (fst(s t)) v=[]) ->
 replay s v k=merged s p v.
Proof.
 induction k as [|k IH];[lia|]. intros T A B Q.
 cbn [replay]. unfold advance. rewrite (A (S k) ltac:(lia)).
 destruct (Nat.eq_dec p k) as [->|Ne].
 - unfold merged. destruct (ArbResults.results (fst(s k)) v);[contradiction|reflexivity].
 - rewrite (Q k ltac:(lia)). apply IH;[lia|intros t0 T0;apply A;lia|exact B|intros;apply Q;lia].
Qed.
Theorem necessary init env s p k h n v z:
 DutTrace.legal init env s h -> covers env s h -> (0<p<k /\ k<h)%nat -> 0<v<128 ->
 ready env s p h -> StqFastHistory.active s p h -> quiet s (S p) h v ->
 mem_result (fst(s p)) n v z ->
 NpcDeepLdIqNetworks.read (fst(s k)) v<>replay s v h ->
 changed s p k h n v.
Proof.
 intros H C T V R A Q M Diff.
 pose proof (NpcDeepLdIqLsuStable.bypass init env s h p k v n z H C T ltac:(lia) R Q (or_intror M)) as F.
 pose proof (prefix _ _ _ _ (S k) H ltac:(lia)) as K.
 assert (Eq:NpcDeepLdIqNetworks.read (fst(s k)) v=replay s v k).
 { unfold NpcDeepLdIqNetworks.read.
   rewrite <- StqDataProducer.forward_value,<- (StqDataProducer.edge _ _ _ _ v K (proj1 (R k ltac:(lia))) ltac:(lia)),
     (StqDataProducer.history _ _ _ _ _ K V). unfold StqDataProducer.from_sources. now rewrite F. }
 rewrite Eq in Diff.
 destruct (last s k h v ltac:(lia) ltac:(intros t0 T0;apply A;lia) Diff) as (u&y&U&Y&Af&Rest).
 destruct (StateNextProducer.origin _ _ _ _ v y (prefix _ _ _ _ u H ltac:(lia)) ltac:(lia) Y) as [m B].
 destruct (NpcDeepLdIqAgSettled.later init env s h p u v n z m y H C ltac:(lia) ltac:(lia)
   R Q (or_intror M) B) as [<- [Un [_ Load]]].
 destruct (NpcDeepLdIqLsuSecond.unique init env s h p u n v z y H (proj1 C) ltac:(lia) Un M Load)
   as (_&q&J&Held&W&W'&D&S0&D'&S1&Idle).
 assert (Mid:forall t,(p<t<u)%nat -> ArbResults.results (fst(s t)) v=[]).
 { intros t G. destruct (ArbResults.results (fst(s t)) v) as [|b bs] eqn:X;[reflexivity|exfalso].
   destruct (StateNextProducer.origin _ _ _ _ v b (prefix _ _ _ _ t H ltac:(lia)) ltac:(lia)
     ltac:(rewrite X;now left)) as [m B0].
   destruct (NpcDeepLdIqAgSettled.later init env s h p t v n z m b H C ltac:(lia) ltac:(lia)
     R Q (or_intror M) B0) as [<- [_ [_ Ld]]].
   destruct (proj1 Held t ltac:(lia)) as [V0 [I _]].
   pose proof (NpcDeepLdIqLsuCross.same init env s h t n v b q H (proj1 C) ltac:(lia) Ld J V0 I).
   rewrite (Idle t G) in H0. discriminate. }
 pose proof (NpcDeepLdIqLsuStable.present _ _ _ _ M) as Z0.
 rewrite <- (ExLoadReplay.replace_results _ _ _ _ v (prefix _ _ _ _ p H ltac:(lia))) in Z0.
 pose proof (first s p k v z ltac:(lia) ltac:(intros t0 T0;apply A;lia) Z0 ltac:(intros;apply Mid;lia)) as Old.
 exists u,q. refine (conj U (conj J (conj Un (conj Held (conj W (conj W' (conj D (conj S0
   (conj D' (conj S1 (conj Mid (conj Rest (conj (eq_trans Eq Old) (conj Af _)))))))))))))).
 rewrite Old,Af in Diff. exact Diff.
Qed.
End PipelineIntegerReplay.
