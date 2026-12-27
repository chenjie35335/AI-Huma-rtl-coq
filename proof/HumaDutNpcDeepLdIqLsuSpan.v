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

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutPipelineCoverage HumaDutPipelineJoint
 HumaDutNpcDeepLdIssue HumaDutNpcDeepLdWindow HumaDutNpcDeepLdIqMemory HumaDutNpcDeepLdArrival
 HumaDutNpcDeepLdIntact HumaDutNpcDeepLdIqUnique HumaDutNpcDeepLdIqLifetime HumaDutNpcDeepLdIqGuard
 HumaDutNpcDeepLdIqCard HumaDutNpcDeepLdIqFit HumaDutNpcDeepLdIqFree HumaDutNpcDeepLdIqPicker
 HumaDutNpcDeepLdIqActiveAge HumaDutNpcDeepLdIqReturn HumaDutNpcDeepLdIqRelease HumaDutLdOwnerRead
 HumaDutNpcDeepLdBrLive HumaDutNpcDeepTagUnited HumaDutFrontRetired.

From Huma Require Import HumaDutNpcDeepLdKeep HumaDutNpcDeepLdArmed HumaDutNpcDeepLdDistinct
 HumaDutNpcDeepLdAg HumaDutCsrPathIqLoadResult HumaDutCsrPathIqLoadPending HumaDutExLoadAgUpdate
 HumaDutStateNextProducer HumaDutWbRobRetained HumaDutNpcDeepLdWrite HumaDutNpcDeepLdMask
 HumaDutExLoadQueue.
Module NpcDeepLdIqLsuSpan.
Import NpcDeepLdWindow WbRobRetained StateNextProducer.
Lemma launches init env s j:
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j -> NpcDeepLdArrival.local env s j.
Proof.
 intros P B.
 assert (O:NpcDeepLdIqUnique.isolated s j).
 { apply (NpcDeepLdIqActiveAge.reduce _ _ _ _ P B).
   apply NpcDeepLdIqRelease.reduce.
   exact (proj2 (NpcDeepLdIqReturn.maintained _ _ _ _ P B
     (PipelineJoint.sufficient _ _ _ _ P B (proj1 (PipelineCoverage.combined _ _ _ _ P B))))). }
 apply (NpcDeepLdIntact.reduce _ _ _ _ P).
 apply (NpcDeepLdIqUnique.reduce _ _ _ _ P).
 apply (NpcDeepLdIqLifetime.reduce _ _ _ _ P).
 apply (NpcDeepLdIqGuard.reduce _ _ _ _ P).
 apply (NpcDeepLdIqCard.reduce _ _ _ _ P).
 apply (NpcDeepLdIqFit.reduce _ _ _ _ P).
 apply (NpcDeepLdIqFree.reduce _ _ _ _ P).
 exact (NpcDeepLdIqPicker.reduce _ _ _ _ P O).
Qed.

Lemma written init env s h p n a z :
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> (p<h)%nat ->
 mem_result (fst(s p)) n a z -> (0<p)%nat /\
 exists q,0<=q<64 /\ LdOwnerRead.index (fst(s p)) q=Z.of_nat n /\
 NpcDeepLdAg.sent (fst(s p)) q=true /\ NpcDeepLdKeep.writing (fst(s p)) q=true.
Proof.
 intros L N P M.
 destruct (CsrPathIqLoadResult.selected _ _ _ _ _ _ _ _ L N P M) as (T&r&q&I&X&F&Q&Z0).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ p L ltac:(lia))) as [d H].
 split;[exact T|]. exists q. split;[exact Q|]. split;[exact Z0|].
 split;[exact (NpcDeepLdIqMemory.sent _ _ _ _ H I X F)|].
 rewrite (NpcDeepLdWrite.actual _ _ H q Q). destruct X as (b&J&Y&->).
 pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) NpcDeepLdMask.check r I) b J) as X.
 unfold NpcDeepLdMask.linked in X. unfold LdOwnerRead.linked in Y. rewrite Y,Z.eqb_refl in X.
 apply existsb_exists in X as (c&A&T0).
 unfold NpcDeepLdMask.compatible in T0. rewrite !andb_true_iff,!Z.eqb_eq in T0. destruct T0 as [[[B C] D] E].
 apply existsb_exists. exists c. split;[exact A|]. unfold NpcDeepLdMask.matched,ExLoadQueue.address.
 now rewrite B,C,D,E,Z.eqb_refl,andb_true_r.
Qed.
Definition held (s:nat->IFF) p u q n :=
 (forall t,(p<=t<=u)%nat -> present s q t=true /\ LdOwnerRead.index (fst(s t)) q=Z.of_nat n /\
     ExLoadAgUpdate.accepted (fst(s t)) q=false) /\
 (forall t,(p<=t<u)%nat -> pushed s q t=false).
Theorem repeated init env s h p u n a z y :
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> (p<u<h)%nat ->
 unallocated s p u n -> mem_result (fst(s p)) n a z -> mem_result (fst(s u)) n a y ->
 (0<p)%nat /\ exists q,0<=q<64 /\ held s p u q n /\
 NpcDeepLdKeep.writing (fst(s p)) q=true /\ NpcDeepLdKeep.writing (fst(s u)) q=true.
Proof.
 intros L N T G M M'.
 destruct (written _ _ _ _ p _ _ _ L N ltac:(lia) M) as (P&b&B&Z0&S0&D).
 destruct (written _ _ _ _ u _ _ _ L N ltac:(lia) M') as (_&q&Q&Z1&S1&E).
 pose proof (prefix _ _ _ _ u L ltac:(lia)) as K.
 assert (Nk:StqFastTypeQPlain.no_atomic s u) by (intros t i Y;apply N;lia).
 destruct (NpcDeepTagUnited.maintained _ _ _ _ K Nk (FrontRetired.pending _ _ _ _ K Nk)) as [Dr [_ F]].
 assert (A:forall r,0<=r<64 -> active s u r).
 { intros r X. exact (NpcDeepLdIssue.maintained _ _ _ _ _ K X Dr F (CsrPathIqLoadPending.closes _ _ _ _ K Nk)). }
 destruct (NpcDeepLdBrLive.previous_generation _ _ _ _ q u n (prefix _ _ _ _ (S u) L ltac:(lia)) ltac:(lia)
   Q (A _ Q) (proj1 (andb_prop _ _ S1)) Z1) as (k&W&_).
 assert (R:(k<p)%nat).
 { pose proof (proj1 W) as U. destruct (Nat.lt_ge_cases k p);[assumption|].
   pose proof (proj2 (allocation _ _ _ _ _ _ _ K Q W Z1)) as X.
   rewrite (G k ltac:(lia)) in X. discriminate. }
 assert (V:forall t,(p<=t<=u)%nat -> present s q t=true /\ LdOwnerRead.index (fst(s t)) q=Z.of_nat n).
 { intros t I. split;[|exact (eq_trans (f_equal (@fst Z Z) (older _ _ _ _ _ _ t K Q W ltac:(lia))) Z1)].
   destruct t as [|t];[lia|]. destruct (Nat.eq_dec t k) as [->|J].
   - exact (proj1 (proj2 W)).
   - exact (proj1 (proj2 (proj2 (proj2 W)) t ltac:(lia))). }
 destruct (V p ltac:(lia)) as [X Y].
 pose proof (NpcDeepLdDistinct.exclusive _ _ _ p q b n (prefix _ _ _ _ (S p) K ltac:(lia)) P Q
   ltac:(intros t I;apply A;lia) X Y B ltac:(intros t I;apply A;lia) (proj1 (andb_prop _ _ S0)) Z0) as Eq. subst b.
 split;[exact P|]. exists q. split;[exact Q|]. split;[|auto]. split.
 - intros t I. destruct (V t I) as [Z2 Z3]. split;[exact Z2|]. split;[exact Z3|].
   destruct (ExLoadAgUpdate.accepted _ _) eqn:J;[|reflexivity].
   pose proof (prefix _ _ _ _ t K ltac:(lia)) as Lt.
   destruct (NpcDeepLdArrival.launch _ _ _ _ L (proj1 (launches _ _ _ _ L N)) t ltac:(lia) q Q
     (NpcDeepLdArrival.prior _ _ _ _ _ Lt Q ltac:(lia) J)) as (r&(Rt&U&C&H)&D0&U0).
   assert (r=k).
   { destruct (Nat.lt_trichotomy r k) as [W0|[W0|W0]];[|exact W0|].
     - pose proof (proj2 (H k ltac:(lia))). rewrite (proj1 (proj2 (proj2 W))) in H0. discriminate.
     - pose proof (proj2 (proj2 (proj2 (proj2 W)) r ltac:(lia))). congruence. }
   subst r. assert (O:NpcDeepLdArmed.issued env s p q).
   { exists k. split;[split;[lia|split;[exact U|split;[exact C|intros w J0;apply H;lia]]]|].
     split;[exact D0|intros w J0;apply U0;lia]. }
   pose proof (NpcDeepLdArmed.armed _ _ _ _ _ (prefix _ _ _ _ p K ltac:(lia)) Q O) as S2.
   unfold NpcDeepLdAg.sent in S0. unfold NpcDeepLdKeep.state in S2. rewrite S2,andb_false_r in S0. discriminate.
 - intros t I. exact (proj2 (proj2 (proj2 (proj2 W)) t ltac:(lia))).
Qed.
End NpcDeepLdIqLsuSpan.
