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

From Huma Require Import HumaDutWbRob.

From Huma Require Import HumaDutStqFastTypeQBHeldRelay HumaDutStqFastTypeQBHeldSelectAlu.

From Huma Require Import HumaDutStqFastTypeQBHeldBefore.

From Huma Require Import HumaDutStqFastTypeQBHeldSpan HumaDutStqFastTypeQBHeldIntSafe
 HumaDutStqFastTypeQBHeldDelivery.
From Huma Require Import HumaDutStqFastTypeQBHeldWaiting.
Import StqFastTypeQBHeldWaiting.

Import WbRobRetained StqFastTypeQBHeldSelectAlu StqFastTypeQBHeldBefore StqFastTypeQBHeldSpan
 StateNextProducer.
From Huma Require Import HumaDutStqFastTypeQBHeldCsr HumaDutStqFastTypeQBWakePending
 HumaDutCsrPathPendingBit HumaDutRobDoneIndex.
Module StqFastTypeQBWakeFuture.
Lemma alu_pending init env s t j n adr z :
 DutTrace.legal init env s t -> covers env s t -> (j<t)%nat ->
 int_result (fst(s j)) n adr z ->
 Z.testbit (RobIndex.phy_pending (fst(s j)) n) 0=true.
Proof.
 intros L [B [P [O [I C]]]] T A.
 pose proof (StateNextProducer.bound _ _ _ _ (or_introl A)) as N. destruct A as (w&l&r&M&Z&TagEq&X&_).
 destruct (StqFastTypeQBHeldRelay.lookup _ _ _ M) as [u [U [-> H]]].
 pose proof (prefix _ _ _ _ j L ltac:(lia)) as Lj.
 destruct (StqFastTypeQBHeldDelivery.enabled _ _ _ _ _ Lj Z) as [J E].
 assert (Y:WbRob.rob_idx (fst(s j)) (win u)=Z.of_nat n).
 { rewrite <- X,Z2Nat.id;[reflexivity|exact (proj1 (bitSlice_bounds 101 108 _))]. }
 destruct (C j n u ltac:(lia) N U Z Y) as (k&S0&D&F&R).
 pose proof S0 as [K [En [Idx Run]]].
 pose proof (prefix _ _ _ _ k L ltac:(lia)) as Lk.
 pose proof (power _ _ _ _ Lk (Run k ltac:(lia))) as Pow.
 assert (Q:forall p,(p<=t)%nat -> isolated env s p) by (intros p H0 a v b c A;apply O;lia).
 assert (W:forall p,(p<=t)%nat -> StqFastTypeQBHeldBefore.issued s p n) by (intros p H0 a v A;apply (I n N);lia).
 destruct (StqFastTypeQBHeldBefore.before init env s k u n Lk (proj1 K) U N En Idx Pow (Q k ltac:(lia))
    (StqFastTypeQBHeldIntSafe.safe init env s k n u Lk (proj1 K) N U En Idx
      ltac:(intros a i h;apply B;lia) ltac:(intros a h;apply P;lia)) (W k ltac:(lia))) as [Fr [Liv Pen]].
 destruct (span init env s j n u k Lj K N U S0 Fr Liv Pen (W j ltac:(lia)) (Q j ltac:(lia)) F R) as [Un V].

 exact (proj2 (V (StqFastTypeQBHeldCsr.powered _ _ _ _ _ Lj Z))).
Qed.
Lemma step init env s t j q n adr z :
 DutTrace.legal init env s t -> covers env s t -> (q<=j<t)%nat ->
 unallocated s q j n -> StateNextProducer.issued (fst(s j)) n adr z ->
 Z.testbit (RobIndex.phy_pending (fst(s q)) n) 0=true.
Proof.
 intros L C Q U I. apply not_false_iff_true. intro A.
 pose proof (CsrPathPendingBit.stable _ _ _ _ q n 0 (prefix _ _ _ _ j L ltac:(lia))
   (StateNextProducer.bound _ _ _ _ I) (proj1 Q) U A) as B.
 destruct I as [I|I].
 - rewrite (alu_pending _ _ _ _ _ _ _ _ L C (proj2 Q) I) in B. discriminate.
 - rewrite (StqFastTypeQBWakePending.memory _ _ _ _ _ _ _ _ L (proj1 C) (proj2 Q) I) in B. discriminate.
Qed.
End StqFastTypeQBWakeFuture.
