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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutMatchDecodeBus.

From Huma Require Import HumaDutWbRobRetained.
Import Bus LoadLogic ReadZero WbRobRetained.

From Huma Require Import HumaDutStqFastTypeQPlain.

From Huma Require Import HumaDutCsrPathRowIssue HumaDutCsrPathRowLaunch
 HumaDutStqFastTypeQBHeldSelectAlu HumaDutWbRob.

From Huma Require Import HumaDutStqFastTypeQBHeldOneIssue.
Import WbRobRetained.

From Huma Require Import HumaDutNpcDeepLdIqActiveAge.
From Huma Require Import HumaDutNpcDeepLdIqBlock HumaDutNpcDeepLdIqRelease
 HumaDutStqFastTypeQBHeldBefore HumaDutRobDoneRecovery HumaDutRobDoneIndex
 HumaDutStqFastTypeQBHeldIntact HumaDutStqFastTypeQBHeldDest HumaDutMatchDecodeBus.

Module NpcDeepLdIqReturn.
Import CsrPathRowIssue CsrPathRowLaunch WbRobRetained StqFastTypeQBHeldOneIssue
 StqFastTypeQBHeldSelectAlu MatchDecodeBus StqFastTypeQBHeldBefore StqFastTypeQBHeldIntact.
Definition launches (env:nat->State) (s:nat->IFF) j :=
 forall k n u,(0<k<j)%nat -> (n<128)%nat -> (u<6)%nat ->
    flag (fst(s k)) (emit u)=true -> tag (fst(s k)) u=Z.of_nat n ->
    powered (env k)=true -> safe s k n u.
Definition handled (s:nat->IFF) q n u k :=
 RobRecover.live (fst(s k)) n -> Z.testbit (RobIndex.phy_pending (fst(s k)) n) 0=true ->
 delayed s q n u k.
Definition origin (s:nat->IFF) q n u :=
 exists k,NpcDeepLdIqRelease.returned s q n u k /\ handled s q n u k.
Definition local env s j := launches env s j /\
 forall q n u,(0<q<=j)%nat -> (n<128)%nat -> (u<6)%nat ->
    WbRob.enabled (fst(s q)) (win u)=true -> WbRob.rob_idx (fst(s q)) (win u)=Z.of_nat n ->
    origin s q n u.
Definition result (s:nat->IFF) q n u :=
 exists k,NpcDeepLdIqRelease.returned s q n u k /\ fresh s k u /\ unallocated s k q n.
Definition responses s j :=
 forall q n u,(0<q<=j)%nat -> (n<128)%nat -> (u<6)%nat ->
    WbRob.enabled (fst(s q)) (win u)=true -> WbRob.rob_idx (fst(s q)) (win u)=Z.of_nat n ->
    result s q n u.
Lemma valid s j : responses s j -> NpcDeepLdIqRelease.valid s j.
Proof.
 intros A q Q n u (_&U&E&Y). refine (A q n u ltac:(lia) _ U E Y).
 pose proof (bitSlice_bounds 101 108 (word (fst(s q)) (ReadZero.id (WbRob.packet (win u))))) as B.
 change (0<=WbRob.rob_idx (fst(s q)) (win u)<128) in B. assert (Z.of_nat n<128) by (rewrite <-Y;exact (proj2 B)). lia.
Qed.
Lemma previous s j k n : responses s j -> (k<=S j)%nat -> (n<128)%nat ->
 StqFastTypeQBHeldBefore.issued s k n.
Proof.
 intros A K N q l Q B V X.
 destruct (A q n l ltac:(lia) N B V X) as (v&[(T&F&Z&H) W]&Fr&U).
 exists v. split;[|lia]. split;[lia|]. exact (conj B (conj F (conj Z (conj Fr U)))).
Qed.
Lemma isolate init env s j :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 responses s j -> StqFastTypeQBHeldBefore.isolated env s j.
Proof.
 intros L B A q n t m Q X F N S0.
 refine (NpcDeepLdIqBlock.excluded init env s q n t m
   (prefix _ _ _ _ (S q) L ltac:(lia)) X F N ltac:(intros a i T;apply B;lia) _ S0).
 apply (NpcDeepLdIqActiveAge.reduce init env s q (prefix _ _ _ _ q L ltac:(lia))
     ltac:(intros a i T;apply B;lia)).
 apply NpcDeepLdIqRelease.reduce. intros p P v u O. exact (valid _ _ A p ltac:(lia) v u O).
Qed.
Theorem maintained init env s j :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j -> local env s j ->
 responses s j /\ NpcDeepLdIqRelease.valid s j.
Proof.
 intros L B [G D]. enough (A:responses s j) by (exact (conj A (valid _ _ A))).
 intro q. induction q as [q IH] using lt_wf_ind. intros n u Q N U E Y.
 destruct (D _ _ _ Q N U E Y) as (k&A&M). pose proof A as [[T [F [Z H]]] W].
 pose proof (prefix _ _ _ _ k L ltac:(lia)) as P.
 pose proof (power _ _ _ _ P (H k ltac:(lia))) as P0.
 assert (R:responses s k) by (intros p v l X;apply (IH p ltac:(lia));lia).
 destruct (before init env s k u n P (proj1 T) U N F Z P0
   (isolate _ _ _ _ P ltac:(intros a i O0;apply B;lia) R)
   (G k n u ltac:(lia) N U F Z P0) (previous _ _ k _ R ltac:(lia) N)) as (Fr&Liv&Pend).
 exists k. exact (conj A (conj Fr (extend _ _ _ _ _ _ _
     (prefix _ _ _ _ q L (proj2 Q)) N T Liv (M Liv Pend)))).
Qed.
Theorem intact init env s j :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j -> local env s j ->
 forall k n u,(0<k<=j)%nat -> (n<128)%nat -> (u<6)%nat ->
 flag (fst(s k)) (emit u)=true -> tag (fst(s k)) u=Z.of_nat n ->
 powered (env k)=true -> (k=j -> safe s k n u) ->
 fresh s k u /\ RobRecover.live (fst(s k)) n /\ Z.testbit (RobIndex.phy_pending (fst(s k)) n) 0=true.
Proof.
 intros L B A k n u K N U E Y P G. pose proof (proj1 (maintained _ _ _ _ L B A)) as R.
 apply (before init env s k u n (prefix _ _ _ _ k L (proj2 K)) (proj1 K) U N E Y P).
 - intros q v t m Q. apply (isolate _ _ _ _ L B R). lia.
 - destruct (Nat.eq_dec k j);[auto|exact (proj1 A k n u ltac:(lia) N U E Y P)].
 - exact (previous _ _ k _ R ltac:(lia) N).
Qed.
Theorem issued init env s j n u :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j -> local env s j ->
 (0<j)%nat -> (n<128)%nat -> (u<6)%nat ->
 WbRob.enabled (fst(s j)) (win u)=true -> WbRob.rob_idx (fst(s j)) (win u)=Z.of_nat n ->
 exists k, emission s j n k u /\ (k<j)%nat /\ StqFastTypeQBHeldDest.dest (fst(s k)) u=WbRob.regtag (fst(s j)) (win u).
Proof.
 intros L B A J N U E Y.
 destruct (proj1 (maintained _ _ _ _ L B A) j n u ltac:(lia) N U E Y) as (k&[(T&F&Z&H) W]&Fr&D).
 exists k. split;[|split;[lia|exact W]]. split;[lia|]. exact (conj U (conj F (conj Z (conj Fr D)))).
Qed.
Theorem at_port s k : responses s k -> forall j u n, (0<j<=k)%nat -> (u<6)%nat ->
 WbRob.enabled (fst(s j)) (win u)=true -> WbRob.rob_idx (fst(s j)) (win u)=Z.of_nat n ->
 exists t,NpcDeepLdIqRelease.returned s j n u t /\ emission s j n t u.
Proof.
 intros A j u n J U E Y.
 pose proof (bitSlice_bounds 101 108 (word (fst(s j)) (ReadZero.id (WbRob.packet (win u))))) as B.
 change (0<=WbRob.rob_idx (fst(s j)) (win u)<128) in B.
 assert (Z.of_nat n<128) by (rewrite <-Y;exact (proj2 B)). destruct (A j n u J ltac:(lia) U E Y) as (t&P&Fr&D).
 pose proof P as [(T&F&Z&H0) W].
 exists t. split;[exact P|]. split;[lia|]. exact (conj U (conj F (conj Z (conj Fr D)))).
Qed.
End NpcDeepLdIqReturn.
