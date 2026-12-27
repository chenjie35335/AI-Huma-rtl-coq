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
From Huma Require Import HumaDutLoadCore.
Import Bus LoadLogic.

From Huma Require Import HumaDutWbRobRetained.
From Huma Require Import HumaDutStateNextProducer.

From Huma Require Import HumaDutStqFastTypeQBHeldAccount HumaDutStqFastTypeQBHeldOnceEdge.
From Huma Require Import HumaDutStqFastTypeQBHeldWaiting.
Import StqFastTypeQBHeldWaiting.

Import WbRobRetained StqFastTypeQBHeldAccount StqFastTypeQBHeldOnceEdge StateNextProducer.
From Huma Require Import HumaDutCsrPathIqPairSource HumaDutCsrPathIqPairUnique HumaDutNpcDeepTagUnited HumaDutExDivTrace HumaDutStqFastTypeQBHeldTime.
Module StqFastTypeQBHeldSeedOwner.
Import StqFastTypeQBHeldTime.
Lemma rst env q: DutTrace.signal (env q) reset_n_id 1 1 -> ExDivTrace.rst env q=true.
Proof. intros [_ V]. unfold ExDivTrace.rst,flag,word. rewrite V. reflexivity. Qed.
Lemma match_at init env s t p n a z :
 DutTrace.legal init env s t -> covers env s t -> (p<t)%nat -> a<>0 ->
 memory (fst(s p)) a -> StateNextProducer.issued (fst(s p)) n a z -> has (fst(s p)) a n.
Proof.
 intros L C P A M I. destruct (writers _ _ _ _ p L C P a) as [D W].
 exact (matched _ _ _ _ _ (prefix _ _ _ _ p L ltac:(lia)) A D W M n z I).
Qed.
Theorem pair init env s t k p q n m a :
 DutTrace.legal init env s t -> covers env s t -> (1<k /\ Nat.pred k<=p<t /\ k<=q<t)%nat ->
 DutTrace.signal (env (Nat.pred k)) reset_n_id 1 1 -> ready env s k t ->
 quiet s k t a -> has (fst(s p)) a m -> has (fst(s q)) a n ->
 m=n /\ unallocated s (Nat.min p q) (Nat.max p q) n.
Proof.
 intros L C T R Y Q H J.
 pose proof (proj1 C) as N. pose proof (proj1 (NpcDeepTagUnited.maintained _ _ _ _ L N (proj1 (proj2 C)))) as D.
 destruct (StqFastTypeQBHeldOnceEdge.history _ _ _ _ k q _ _ L D ltac:(lia) Q J) as [[V B] U].
 assert (A:has (fst(s (Nat.min k p))) a m /\ unallocated s (Nat.min k p) p m).
 { destruct (Nat.le_gt_cases k p);[rewrite Nat.min_l by lia|rewrite Nat.min_r by lia].
   - exact (StqFastTypeQBHeldOnceEdge.history _ _ _ _ k p _ _ L D ltac:(lia) Q H).
   - split;[exact H|intros i E;lia]. }
 destruct A as [[W G] Z].
 pose proof (rst env k (proj1 (Y k ltac:(lia)))) as P.
 assert (E:ExDivTrace.rst env (Nat.min k p)=true).
 { destruct (Nat.eq_dec (Nat.min k p) k) as [->|F];[assumption|].
   replace (Nat.min k p) with (Nat.pred k) by lia. exact (rst _ _ R). }
 destruct (CsrPathIqPairUnique.pair _ _ _ _ (Nat.min k p) k m n L N ltac:(lia) E P
  (CsrPathIqPairSource.active _ _ _ _ W) (CsrPathIqPairSource.active _ _ _ _ V) (eq_trans G (eq_sym B))) as [-> X].
 split;[reflexivity|]. intros i I. destruct (Nat.lt_ge_cases i k);[apply X|].
 - lia.
 - destruct (Nat.lt_ge_cases i p);[apply Z|apply U];lia.
Qed.
End StqFastTypeQBHeldSeedOwner.
