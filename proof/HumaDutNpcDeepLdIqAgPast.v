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

From Huma Require Import HumaDutNpcDeepLdWindow HumaDutStqFastTypeQPlain.
Import NpcDeepLdWindow.

From Huma Require Import HumaDutNpcDeepLdIssue HumaDutFrontRetired HumaDutNpcDeepTagUnited.

Import NpcDeepLdWindow.

From Huma Require Import HumaDutStqFastGate HumaDutStqDataMerge HumaDutCsrPathIqLoadPending
 HumaDutNpcDeepLdKeep.
From Huma Require Import HumaDutNpcDeepLdIqAgLive HumaDutStqFastTypeQBHeldSeedOwner
 HumaDutCsrPathIqLoadMatch HumaDutStqFastTypeQBHeldWaiting HumaDutStateNextProducer
 HumaDutNpcDeepLdDistinct HumaDutNpcDeepLdIqMemory HumaDutCsrPathIqLoadResult HumaDutNpcDeepLdAg.
From Huma Require Import HumaDutNpcDeepLdArmed HumaDutNpcDeepLdBrLive HumaDutLdOwnerHistory
 HumaDutWbRobRetained HumaDutStqFastTypeQBHeldTime HumaDutStqFastTypeQBHeldOnceEdge
 HumaDutStqFastTypeQBWakePending HumaDutLdOwnerRead.
Module NpcDeepLdIqAgPast.
Import WbRobRetained StqFastTypeQBHeldWaiting.
Lemma earlier init env s k p q m :
 DutTrace.legal init env s (S k) -> (0<p<k)%nat -> 0<=q<64 -> active s k q ->
 present s q k=true -> LdOwnerRead.index (fst(s k)) q=Z.of_nat m ->
 NpcDeepLdArmed.issued env s k q -> unallocated s p k m ->
 NpcDeepLdArmed.issued env s p q /\ LdOwnerRead.index (fst(s p)) q=Z.of_nat m.
Proof.
 intros L T Q A B E (r&(R&X&Y&Z)&V&U) G.
 destruct (NpcDeepLdBrLive.previous_generation _ _ _ _ q k m L ltac:(lia) Q A B E) as (h&W&_).
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 assert (r=h).
 { pose proof (recent _ _ _ _ W) as J. assert (J0:LdOwnerHistory.latest s k q=Some r).
   { apply LdOwnerHistory.most_recent. split;[exact R|]. split;[exact Y|intros u I;exact (proj2 (Z u I))]. }
   congruence. }
 subst h. assert (P:(r<p)%nat).
 { destruct (Nat.lt_ge_cases r p);[assumption|].
   pose proof (proj2 (allocation _ _ _ _ _ _ _ K Q W E)) as F.
   rewrite (G r ltac:(lia)) in F. discriminate. }
 split.
 - exists r. split;[split;[lia|split;[exact X|split;[exact Y|intros u J;apply Z;lia]]]|].
   split;[exact V|intros u J;apply U;lia].
 - exact (eq_trans (f_equal fst (older _ _ _ _ _ _ p K Q W ltac:(lia))) E).
Qed.
Lemma memory init env s k p q m a z :
 DutTrace.legal init env s (S k) -> StqFastTypeQPlain.no_atomic s (S k) ->
 (0<p<k)%nat -> 0<=q<64 ->
 present s q k=true -> LdOwnerRead.index (fst(s k)) q=Z.of_nat m ->
 NpcDeepLdArmed.issued env s k q -> unallocated s p k m ->
 StateNextProducer.mem_result (fst(s p)) m a z -> False.
Proof.
 intros L N T Q B E O G M.
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 assert (Nk:StqFastTypeQPlain.no_atomic s k) by (intros t b Y;apply N;lia).
 destruct (NpcDeepTagUnited.maintained _ _ _ _ K Nk (FrontRetired.pending _ _ _ _ K Nk)) as [Dr [_ F]].
 assert (A:forall r,0<=r<64 -> active s k r).
 { intros r X. exact (NpcDeepLdIssue.maintained _ _ _ _ _ K X Dr F (CsrPathIqLoadPending.closes _ _ _ _ K Nk)). }
 destruct (earlier init env s k p q m L T Q (A q Q) B E O G) as [I D].
 destruct (CsrPathIqLoadResult.selected _ _ _ _ p _ _ _ L N ltac:(lia) M) as (_&r&b&X&Y0&J&G0&Z0).
 pose proof (prefix _ _ _ _ p K ltac:(lia)) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 pose proof (NpcDeepLdIqMemory.sent _ _ _ _ H X Y0 J) as Sent.
 pose proof (NpcDeepLdArmed.armed _ _ _ _ _ P Q I) as S0.
 pose proof (NpcDeepLdDistinct.exclusive _ _ _ p q b m (prefix _ _ _ _ (S p) K ltac:(lia)) (proj1 T) Q
   ltac:(intros t W;apply A;lia) (proj1 (NpcDeepLdArmed.aligned _ _ _ _ _ P Q I)) D G0
   ltac:(intros t W;apply A;lia) (proj1 (andb_prop _ _ Sent)) Z0) as Eq. subst b.
 unfold NpcDeepLdAg.sent in Sent. unfold NpcDeepLdKeep.state in S0. rewrite S0,andb_false_r in Sent. discriminate.
Qed.
Theorem excludes init env s t p k v n z :
 DutTrace.legal init env s t -> covers env s t -> (0<p<k /\ k<t)%nat -> v<>0 ->
 StqFastTypeQBHeldTime.ready env s p t -> StqFastTypeQBHeldOnceEdge.quiet s (S p) t v ->
 StateNextProducer.issued (fst(s p)) n v z ->
 forall i,(12<=i<16)%nat -> StqDataMerge.hit (fst(s k)) v (StqFastGate.feed i)=false.
Proof.
 intros L C T NZ R Q M i I. apply not_true_iff_false. intro H.
 pose proof (prefix _ _ _ _ (S k) L ltac:(lia)) as K.
 assert (N:StqFastTypeQPlain.no_atomic s (S k)) by (intros u b U;apply (proj1 C);lia).
 destruct (NpcDeepLdIqAgLive.age _ _ _ k i v K N I H ltac:(lia)) as (q&m&A&_&B&E&V&D&O).
 pose proof (StqFastTypeQBHeldSeedOwner.match_at _ _ _ _ p n v z L C ltac:(lia) NZ
   (CsrPathIqLoadMatch.memory _ _ _ _ p v L (proj1 C) ltac:(lia) NZ) M) as Y.
 assert (U:StqFastTypeQBHeldOnceEdge.has (fst(s k)) v m).
 { split;[split;[exact V|rewrite D;exact NZ]|exact D]. }
 destruct (StqFastTypeQBHeldSeedOwner.pair _ _ _ _ (S p) p k m n v L C ltac:(lia)
   (proj1 (R p ltac:(lia))) ltac:(intros u W;apply R;lia) Q Y U) as [-> Z0].
 rewrite Nat.min_l,Nat.max_r in Z0 by lia.
 destruct M as [M|M];[|exact (memory init env s k p q m v z K N (proj1 T) A B E O Z0 M)].
 apply (StqFastTypeQBWakePending.pending _ _ _ k q m K
    ltac:(intros u b U0;apply N;lia) ltac:(lia) A B E).
 refine (WbRobRetained.preserve _ _ _ (S p) k m (DutEdge.previous _ _ _ _ K)
   ltac:(lia) (proj1 V) _ _ k ltac:(lia)).
 - intros u W;apply Z0;lia.
 - exact (StqFastTypeQBHeldOnceEdge.cleared _ _ _ _ _ _ _ (prefix _ _ _ _ (S p) L ltac:(lia)) M (Z0 p ltac:(lia))).
Qed.
End NpcDeepLdIqAgPast.
