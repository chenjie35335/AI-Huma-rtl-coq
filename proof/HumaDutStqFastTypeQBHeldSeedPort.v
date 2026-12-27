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

From Huma Require Import HumaDutWbRobRetained.
From Huma Require Import HumaDutStateNextProducer.
From Huma Require Import HumaDutStqWrite HumaDutWbRobEnqueue.

From Huma Require Import HumaDutWbRobNonzero HumaDutWbRob.
From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutGprIqRequest.

From Huma Require Import HumaDutStqFastTypeQBHeldArrival HumaDutStqFastTypeQBHeldOneIssue
 HumaDutStqFastTypeQBHeldRelay HumaDutStqFastTypeQBHeldSelectAlu.

From Huma Require Import HumaDutStqFastTypeQBHeldBefore.

From Huma Require Import HumaDutStqFastTypeQBHeldSpan HumaDutStqFastTypeQBHeldIntSafe
 HumaDutStqFastTypeQBHeldDelivery.
From Huma Require Import HumaDutStqFastTypeQBHeldWaiting HumaDutStqFastTypeQBHeldArrival HumaDutWbRobNonzero HumaDutWbRobEnqueue HumaDutGprIqRequest.
Import StqFastTypeQBHeldWaiting.

Import WbRobRetained StqFastTypeQBHeldOneIssue StqFastTypeQBHeldSelectAlu StqFastTypeQBHeldBefore
 StqFastTypeQBHeldSpan StateNextProducer.
Module StqFastTypeQBHeldSeedPort.
Lemma result init env s t j n adr z :
 DutTrace.legal init env s t -> covers env s t -> (j<t)%nat ->
 int_result (fst(s j)) n adr z ->
 exists k u, emission s j n k u /\ (k<j)%nat /\ WbRob.enabled (fst(s j)) (win u)=true /\
 WbRob.rob_idx (fst(s j)) (win u)=Z.of_nat n /\ singular s j n u k /\
 (exists d m, WbRobNonzero.allocated_lane s j n d m /\ StqWrite.flag_of (fst(s(S d))) (GprIqRequest.fire m)=true).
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

 exists k,u. split;[split;[lia|exact (conj U (conj En (conj Idx (conj Fr Un))))]|].
 split;[lia|]. split;[exact E|]. split;[exact Y|]. split;[exact F|].
 destruct (StqFastTypeQBHeldArrival.issued _ _ _ _ _ Lk (proj1 K) U En) as (d&m&[i [Entry _]]&Fire&Act&G&_).
 pose proof (proj1 (proj1 Entry)) as Td.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S d) L ltac:(lia))) as [f Obs].
 assert (Targets:WbRobEnqueue.targets (fst(s(S d))) n m) by exact (conj Act (eq_trans (eq_sym G) Idx)).
 exists d,m. split;[|exact Fire]. split;[|exact Targets]. split;[lia|]. split;[exact (proj1 (WbRobEnqueue.selected _ _ _ _ Obs N Targets))|].
 specialize (Fr d i Entry). rewrite Idx,Nat2Z.id in Fr. intros p Bp. destruct (Nat.lt_ge_cases p k);[apply Fr|apply Un];lia.
Qed.
End StqFastTypeQBHeldSeedPort.
