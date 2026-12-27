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

From Huma Require Import HumaDutArbInteger.

From Huma Require Import HumaDutStqFastTypeQBHeldAccount HumaDutStqFastTypeQBHeldOnceEdge.
From Huma Require Import HumaDutStqFastTypeQBHeldWaiting.
Import StqFastTypeQBHeldWaiting.

Import WbRobRetained StqFastTypeQBHeldAccount StqFastTypeQBHeldOnceEdge StateNextProducer.
From Huma Require Import HumaDutStqFastTypeQBHeldSeedExclusive HumaDutStqFastTypeQBHeldSeedOwner HumaDutStqFastTypeQBHeldSeedIssue HumaDutNpcDeepTagUnited HumaDutStqFastTypeQBHeldTime HumaDutStqFastTypeQBHeldWideTime HumaDutStqFastTypeQBFwdTime HumaDutStqDataForward.
From Huma Require Import HumaDutCsrPathIqIssuer HumaDutWbRobRetained.
Module StqFastTypeQBHeldSeedOnce.
Import StqFastTypeQBHeldTime StqFastTypeQBHeldWideTime StqFastTypeQBFwdTime StqDataForward.
Definition pending (s:nat->IFF) k a :=
 (forall n,has (fst(s k)) a n -> fast (fst(s k)) a=true).
Theorem reduce init env s k a t :
 DutTrace.legal init env s t -> covers env s t -> (1<k<t)%nat -> a<>0 ->
 DutTrace.signal (env (Nat.pred k)) reset_n_id 1 1 -> ready env s k t ->
 pressure s k a t -> quiet s k t a -> pending s k a -> once s k a t.
Proof.
 intros L C B NZ R Y PP QQ K.
 assert (T:forall p n z,(Nat.pred k<=p<t)%nat -> StateNextProducer.issued (fst(s p)) n a z ->
    has (fst(s p)) a n).
 { intros p n z E I. exact (StqFastTypeQBHeldSeedOwner.match_at _ _ _ _ p _ _ _ L C ltac:(lia) NZ
     (CsrPathIqLoadMatch.memory init env s t p a L (proj1 C) (proj2 E) NZ) I). }
 destruct (fast (fst(s k)) a) eqn:F.
 - destruct (StqFastTypeQBHeldSeedIssue.issue _ _ _ _ _ _ L (proj2 B) Y PP F) as (q&J&n&z&G).
   pose proof (T q n z ltac:(lia) (or_introl G)) as A.
   assert (H:forall p m y,(Nat.pred k<=p<t)%nat -> StateNextProducer.issued (fst(s p)) m a y ->
      m=n /\ p=q /\ int_result (fst(s p)) m a y).
   { intros p m y W I. destruct (StqFastTypeQBHeldSeedOwner.pair _ _ _ _ k p q n m _ L C ltac:(lia) R Y QQ (T p m y W I) A) as [-> U].
     split;[reflexivity|]. destruct I as [I|I].
     - split;[|exact I]. destruct (Nat.lt_trichotomy p q) as [D|[D|D]];[|assumption|];exfalso.
       + rewrite Nat.min_l,Nat.max_r in U by lia. exact (StqFastTypeQBHeldSeedExclusive.unique _ _ _ _ p q _ _ _ _ L C ltac:(lia) U I G).
       + rewrite Nat.min_r,Nat.max_l in U by lia. exact (StqFastTypeQBHeldSeedExclusive.unique _ _ _ _ q p _ _ _ _ L C ltac:(lia) U G I).
     - exfalso. rewrite Nat.min_comm,Nat.max_comm in U.
       exact (StqFastTypeQBHeldSeedExclusive.memory _ _ _ _ q p _ _ _ _ L C ltac:(lia) U G I). }
   assert (E:forall p,(Nat.pred k<=p<t)%nat -> busy (fst(s p)) a -> p=q).
   { intros p W (m&y&I). exact (proj1 (proj2 (H p m y W I))). }
   split;[|intros _ p W I;pose proof (E p ltac:(lia) I);lia].
   intros p W I. rewrite (E p ltac:(lia) I). split;[exact F|]. split;[|intros r D X;pose proof (E r ltac:(lia) X);lia].
   assert (No:forall m y, ~mem_result (fst(s q)) m a y).
   { intros m y X. destruct (H q m y ltac:(lia) (or_intror X)) as [-> _].
     exact (StqFastTypeQBHeldSeedExclusive.memory _ _ _ _ q q _ _ _ _ L C ltac:(lia) ltac:(intros i D;lia) G X). }
   destruct (StqFastTypeQBHeldAccount.distinct _ _ _ _ _ n (prefix _ _ _ _ q L ltac:(lia))
    (proj1 (writers _ _ _ _ q L C ltac:(lia) a)) (No n)) as [_ U].
   assert (X:forall p m y,(Nat.pred k<=p<t)%nat -> StateNextProducer.issued (fst(s p)) m a y -> m=n)
     by (intros r m y D V;exact (proj1 (H r m y D V))).
   split;[exact No|].
   intros w l r w' l' r' M M' P P' Q Q'.
   refine (U w l _ w' l' _ (conj M (conj P _)) (conj M' (conj P' _)) Q Q').
   * exact (X q _ (ArbInteger.result (fst(s q)) r) ltac:(lia)
       (or_introl (ex_intro _ w (ex_intro _ l (ex_intro _ r
        (conj M (conj P (conj Q (conj eq_refl eq_refl))))))))).
   * exact (X q _ (ArbInteger.result (fst(s q)) r') ltac:(lia)
       (or_introl (ex_intro _ w' (ex_intro _ l' (ex_intro _ r'
        (conj M' (conj P' (conj Q' (conj eq_refl eq_refl))))))))).

 - split;[|congruence]. intros p W (n&z&G).
   pose proof (proj1 (NpcDeepTagUnited.maintained _ _ _ _ L (proj1 C) (proj1 (proj2 C)))) as D.
   specialize (K n (proj1 (StqFastTypeQBHeldOnceEdge.history _ _ _ _ k p _ _ L D W QQ (T p n z ltac:(lia) G)))).
   congruence.
Qed.
End StqFastTypeQBHeldSeedOnce.
