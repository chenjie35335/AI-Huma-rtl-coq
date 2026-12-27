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

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutNpcDeepLdIssue HumaDutNpcDeepLdWindow
 HumaDutLdOwnerRead HumaDutNpcDeepTagUnited HumaDutFrontRetired.

From Huma Require Import HumaDutNpcDeepLdKeep HumaDutNpcDeepLdDistinct HumaDutCsrPathIqLoadPending
 HumaDutStateNextProducer HumaDutWbRobRetained.

From Huma Require Import HumaDutNpcDeepLdIqLsuSpan HumaDutNpcDeepLdFree.

From Huma Require Import HumaDutNpcDeepLdIqLsuSticky HumaDutNpcDeepLdIqLsuDefer.

From Huma Require Import HumaDutNpcDeepLdIqLsuSecond HumaDutNpcDeepLdIqLsuClean.
From Huma Require Import HumaDutNpcDeepLdIqLsuStableData HumaDutNpcDeepLdIqLsuWbp.
From Huma Require Import HumaDutNpcDeepLdIqLsuPriority.
Module NpcDeepLdIqLsuCross.
Import NpcDeepLdWindow NpcDeepLdIqLsuSpan NpcDeepLdIqLsuSticky NpcDeepLdIqLsuDefer NpcDeepLdKeep
 WbRobRetained StateNextProducer NpcDeepLdIqLsuClean.
Definition safe (s:nat->IFF) p k h n :=
 forall u q,(k<=u<h)%nat -> unallocated s p u n -> 0<=q<64 -> held s p u q n ->
 NpcDeepLdFree.deferred (fst(s p)) q=true -> writing (fst(s u)) q=true ->
 second (fst(s u)) q=true -> NpcDeepLdIqLsuPriority.supported (fst(s p)) q=true /\ vio (fst(s u)) q=false.
Lemma same init env s h j n a z q:
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> (j<h)%nat ->
 StateNextProducer.mem_result (fst(s j)) n a z -> 0<=q<64 ->
 present s q j=true -> LdOwnerRead.index (fst(s j)) q=Z.of_nat n ->
 writing (fst(s j)) q=true.
Proof.
 intros L N J M Q B D.
 pose proof (prefix _ _ _ _ j L ltac:(lia)) as K.
 destruct (written _ _ _ _ _ _ _ _ L N J M) as [P [b [X [E [Y Z]]]]].
 assert (Nk:StqFastTypeQPlain.no_atomic s j) by (intros t i R;apply N;lia).
 destruct (NpcDeepTagUnited.maintained _ _ _ _ K Nk (FrontRetired.pending _ _ _ _ K Nk)) as [Dr [_ F]].
 assert (A:forall r,0<=r<64 -> active s j r).
 { intros r W. exact (NpcDeepLdIssue.maintained _ _ _ _ _ K W Dr F (CsrPathIqLoadPending.closes _ _ _ _ K Nk)). }
 pose proof (NpcDeepLdDistinct.exclusive _ _ _ j q b n (prefix _ _ _ _ (S j) L ltac:(lia)) P Q
     (A _ Q) B D X (A _ X) (proj1 (andb_prop _ _ Y)) E) as Eq. subst b. exact Z.
Qed.
Theorem prior init env s h p k u n a z y:
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> (p<k /\ k<=u<h)%nat ->
 unallocated s p u n -> mem_result (fst(s p)) n a z -> mem_result (fst(s u)) n a y ->
 safe s p k h n ->
 forall t x,(p<=t<=u)%nat -> mem_result (fst(s t)) n a x -> x=z.
Proof.
 intros L N T G M M' Safe t x I X.
 destruct (NpcDeepLdIqLsuStableData.repeated _ _ _ _ p u n a z y L N ltac:(lia) G M M') as
  (q&Q&H&A&_&D&S0&_&_&_&C).
 destruct (proj1 H u ltac:(lia)) as (R&J&_).
 pose proof (same _ _ _ _ _ _ _ _ _ L N (proj2 (proj2 T)) M' Q R J) as W.
 destruct (Safe u q (proj2 T) G Q H D W S0) as [O V].
 destruct (proj1 H t I) as (P&B&_).
 destruct (recover _ _ _ _ t _ _ _ _ L N ltac:(lia) X Q P B) as [_ Z].
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ p L ltac:(lia))) as [d F].
 rewrite <- (NpcDeepLdIqLsuPriority.exact_data _ _ _ _ F Q A D O).
 destruct (Nat.eq_dec t p) as [->|U].
 - symmetry. exact (NpcDeepLdIqLsuPriority.exact_data _ _ _ _ F Q Z D O).
 - destruct (Nat.eq_dec t u) as [->|U'].
   + destruct (C V) as [C0 [C1 _]].
     destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ u L ltac:(lia))) as [e K].
     rewrite (NpcDeepLdIqLsuWbp.response _ _ _ _ K Q ltac:(lia) Z),C1.
     reflexivity.
   + exfalso. pose proof (same _ _ _ _ t _ _ _ _ L N ltac:(lia) X Q P B) as Y.
     assert (H':held s t u q n) by (split;intros r I0;[apply (proj1 H)|apply (proj2 H)];lia).
     pose proof (prefix _ _ _ _ u L ltac:(lia)) as K.
     pose proof (deferred _ _ _ t u _ _ K Q ltac:(lia) H' Y) as D0.
     pose proof (same _ _ _ _ p _ _ _ _ L N ltac:(lia) M Q (proj1 (proj1 H p ltac:(lia)))
       (proj1 (proj2 (proj1 H p ltac:(lia))))) as W0.
     rewrite (proj2 (NpcDeepLdIqLsuSecond.triggered _ _ _ p u _ _ K Q ltac:(lia) H W0 t ltac:(lia) Y)) in D0.
     discriminate.
Qed.
End NpcDeepLdIqLsuCross.
