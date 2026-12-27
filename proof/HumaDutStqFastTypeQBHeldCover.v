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
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import Bus LoadLogic ReadZero.

From Huma Require Import HumaDutWbRobRetained.
From Huma Require Import HumaDutRobDoneIndex.

From Huma Require Import HumaDutWbRob.

From Huma Require Import HumaDutCsrPathRowIssue.
From Huma Require Import HumaDutStqFastTypeQBHeldOneIssue HumaDutStqFastTypeQBHeldSelectAlu
 HumaDutNpcDeepLifeWait HumaDutRobDoneRecovery.

From Huma Require Import HumaDutStqFastTypeQBHeldBefore HumaDutStqFastTypeQBHeldLong
 HumaDutStqFastTypeQBHeldDest.

From Huma Require Import HumaDutStqFastTypeQBHeldSpan HumaDutStqFastTypeQBHeldIntSafe
 HumaDutStqFastTypeQBUnited HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBHeldDelivery.

From Huma Require Import HumaDutStqFastTypeQBHeldWaiting HumaDutStqFastTypeQBHeldChain
 HumaDutNpcDeepLdIqReturn HumaDutNpcDeepLdIqBlock HumaDutNpcDeepLdIqActiveAge HumaDutNpcDeepLdIqRelease.
Module StqFastTypeQBHeldCover.
Import StqFastTypeQBHeldChain CsrPathRowIssue WbRobRetained StqFastTypeQBHeldOneIssue
 StqFastTypeQBHeldSelectAlu StqFastTypeQBHeldBefore StqFastTypeQBHeldLong StqFastTypeQBHeldSpan.
Definition guard (s:nat->IFF) j n k :=
 forall p,(k<p<j)%nat -> unallocated s k p n -> RobRecover.live (fst(s p)) n ->
 Z.testbit (RobIndex.phy_pending (fst(s p)) n) 0=true ->
 flag (fst(s p)) 89879=false /\ NpcDeepLifeWait.survives (fst(s p)) n.
Lemma recover init env s j n u k :
 DutTrace.legal init env s j -> (0<k<j)%nat -> (n<128)%nat -> (u<6)%nat ->
 start s j n u k -> fresh s k u -> RobRecover.live (fst(s k)) n ->
 Z.testbit (RobIndex.phy_pending (fst(s k)) n) 0=true ->
 issued s j n -> isolated env s j -> singular s j n u k -> guard s j n k -> protected s j n k.
Proof.
 intros L K N U T A V Q I O D G p.
 induction p as [p IH] using lt_wf_ind. intro P.
 destruct T as [_ [E [Y R]]].
 pose proof (prefix _ _ _ _ p L ltac:(lia)) as B.
 destruct (span init env s p n u k B ltac:(lia) N U
  ltac:(split;[lia|split;[exact E|split;[exact Y|intros;apply R;lia]]]) A V Q
  ltac:(intros q v q0;apply I;lia) ltac:(intros q v t m q0;apply O;lia)
  ltac:(intros q q0;apply D;lia) ltac:(intros q q0;apply IH;lia)) as [Un Z].
 destruct (Z (power _ _ _ _ B (R p ltac:(lia)))) as [Live Pend].
 exact (G p P Un Live Pend).
Qed.
Section History.
Variable circuit:StqFastTypeQBHeldChain.path.
Variable init:State.
Variable env:nat->State.
Variable s:nat->IFF.
Variable t:nat.
Hypotheses (L:DutTrace.legal init env s t)
 (B:StqFastTypeQPlain.no_atomic s t) (P:StqFastTypeQBUnited.pending env s t).
Definition launched :=
 forall j n u,(0<j<=t)%nat -> (n<128)%nat -> (u<6)%nat ->
 WbRob.enabled (fst(s j)) (win u)=true -> WbRob.rob_idx (fst(s j)) (win u)=Z.of_nat n ->
 StqFastTypeQBHeldChain.earlier circuit s j -> StqFastTypeQBHeldChain.origin circuit s j n u.
Definition recovery :=
 forall j n u k,(0<j<=t)%nat -> (n<128)%nat -> (u<6)%nat ->
 WbRob.enabled (fst(s j)) (win u)=true -> WbRob.rob_idx (fst(s j)) (win u)=Z.of_nat n ->
 circuit s j n u k -> start s j n u k -> fresh s k u ->
 StqFastTypeQBHeldDest.dest (fst(s k)) u=WbRob.regtag (fst(s j)) (win u) ->
 guard s j n k.
Hypotheses (Launch:launched) (Guard:recovery).
Definition proof_at j n u :=
 exists k,circuit s j n u k /\ NpcDeepLdIqRelease.returned s j n u k /\
 singular s j n u k /\ protected s j n k /\ emission s j n k u.
Definition all j :=
 forall p n u,(0<p<j)%nat -> (n<128)%nat -> (u<6)%nat ->
 WbRob.enabled (fst(s p)) (win u)=true -> WbRob.rob_idx (fst(s p)) (win u)=Z.of_nat n ->
 proof_at p n u.
Lemma isolation j : (j<=t)%nat -> all j -> isolated env s j.
Proof.
 intros J A q n b m Q X F N S0.
 refine (NpcDeepLdIqBlock.excluded init env s q n b m
   (prefix _ _ _ _ (S q) L ltac:(lia)) X F N ltac:(intros a i T;apply B;lia) _ S0).
 apply (NpcDeepLdIqActiveAge.reduce init env s q (prefix _ _ _ _ q L ltac:(lia))
     ltac:(intros a i T;apply B;lia)).
 apply NpcDeepLdIqRelease.reduce. intros p M v u (_&U&E&Y).
 pose proof (bitSlice_bounds 101 108 (word (fst(s p)) (ReadZero.id (WbRob.packet (win u))))) as Z.
 change (0<=WbRob.rob_idx (fst(s p)) (win u)<128) in Z. rewrite Y in Z.
 destruct (A p v u ltac:(lia) ltac:(lia) U E Y) as (k&_&D&_&_&_&_&_&_&Fr&Un).
 exists k. exact (conj D (conj Fr Un)).
Qed.
Lemma emitted j n : all j -> (n<128)%nat -> issued s j n.
Proof.
 intros A N q u Q U E Y. destruct (A q n u Q N U E Y) as (k&_&[[T _] _]&_&_&W).
 exists k;split;[exact W|lia].
Qed.
Lemma maintained : all (S t).
Proof.
 intro j. induction j as [j IH] using lt_wf_ind. intros n u J N U E Y.
 assert (A:all j) by (intros p v w H;apply (IH p ltac:(lia));lia).
 assert (D:StqFastTypeQBHeldChain.earlier circuit s j).
 { intros p v w H M W F X. destruct (A p v w H M W F X) as (k&G&_&_&_&Z).
   exists k. auto. }
 destruct (Launch j n u ltac:(lia) N U E Y D) as (k&C&T&Z&M).
 pose proof T as [K [F [X R]]].
 pose proof (prefix _ _ _ _ k L ltac:(lia)) as Lk.
 pose proof (prefix _ _ _ _ j L ltac:(lia)) as Lj.
 pose proof (power _ _ _ _ Lk (R k ltac:(lia))) as V.
 pose proof (isolation j ltac:(lia) A) as O.
 pose proof (emitted j n A N) as I.
 destruct (before init env s k u n Lk (proj1 K) U N F X V
   ltac:(intros a b c d h;apply O;lia) (StqFastTypeQBHeldIntSafe.safe init env s k n u Lk (proj1 K) N U F X
      ltac:(intros a i h;apply B;lia) ltac:(intros a h;apply P;lia)) ltac:(intros a b h;apply I;lia)) as [Fr [Liv Pen]].
 pose proof (recover _ _ _ _ _ _ _ Lj K N U T Fr Liv Pen I O M
   (Guard j n u k ltac:(lia) N U E Y C T Fr Z)) as G.
 pose proof (proj1 (span init env s j n u k Lj K N U T Fr Liv Pen I O M G)) as Un.
 exists k. split;[exact C|]. split;[exact (conj T Z)|]. split;[exact M|]. split;[exact G|].
 split;[lia|exact (conj U (conj F (conj X (conj Fr Un))))].
Qed.
Theorem combined : NpcDeepLdIqReturn.responses s t /\ StqFastTypeQBHeldWaiting.covers env s t.
Proof.
 pose proof maintained as A.
 assert (D:all t) by (intros p n u h;apply A;lia).
 split.
 - intros p n u Q N U E Y. destruct (A p n u ltac:(lia) N U E Y) as (k&_&T&_&_&_&_&_&_&Fr&Un).
   exists k. exact (conj T (conj Fr Un)).
 - split;[exact B|]. split;[exact P|]. split;[exact (isolation t ltac:(lia) D)|].
   split;[intros n;apply emitted;exact D|].
   intros j n u J N U S0 Y.
   pose proof (proj2 (StqFastTypeQBHeldDelivery.enabled _ _ _ _ _ (prefix _ _ _ _ j L ltac:(lia)) S0)) as E.
   destruct (D j n u J N U E Y) as (k&_&[T Z]&M&G&_).
   exists k. exact (conj T (conj Z (conj M G))).
Qed.
End History.
End StqFastTypeQBHeldCover.
