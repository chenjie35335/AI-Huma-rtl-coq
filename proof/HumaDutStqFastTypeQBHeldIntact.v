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
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutWbRobRetained.
From Huma Require Import HumaDutRobDoneIndex.
From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutWbRob.

From Huma Require Import HumaDutCsrPathRowLaunch.
From Huma Require Import HumaDutCsrPathRowIssue.
From Huma Require Import HumaDutStqFastTypeQBHeldOneIssue HumaDutStqFastTypeQBHeldSelectAlu
 HumaDutNpcDeepLifeWindow HumaDutRobDoneRecovery.

From Huma Require Import HumaDutStqFastTypeQBHeldBefore HumaDutStqFastTypeQBHeldAll HumaDutStqFastTypeQBHeldLong HumaDutStqFastTypeQBHeldDest.
Module StqFastTypeQBHeldIntact.
Import CsrPathRowIssue CsrPathRowLaunch WbRobRetained StqFastTypeQBHeldOneIssue StqFastTypeQBHeldSelectAlu MatchDecodeBus StqFastTypeQBHeldBefore StqFastTypeQBHeldLong.
Definition delayed (s:nat->IFF) j n (u:nat) k :=
 (S k<j)%nat -> unallocated s (S k) j n.
Definition history env (s:nat->IFF) j :=
 isolated env s j /\
 (forall k n u,(0<k<j)%nat -> (n<128)%nat -> (u<6)%nat ->
    flag (fst(s k)) (emit u)=true -> tag (fst(s k)) u=Z.of_nat n ->
    powered (env k)=true -> safe s k n u) /\
 (forall q n u k,(0<q<=j)%nat -> (n<128)%nat -> (u<6)%nat ->
    WbRob.enabled (fst(s q)) (win u)=true -> WbRob.rob_idx (fst(s q)) (win u)=Z.of_nat n ->
    start s q n u k -> StqFastTypeQBHeldDest.dest (fst(s k)) u=WbRob.regtag (fst(s q)) (win u) ->
    RobRecover.live (fst(s k)) n -> Z.testbit (RobIndex.phy_pending (fst(s k)) n) 0=true ->
    delayed s q n u k).
Lemma extend init env s q n u k :
 DutTrace.legal init env s q -> (n<128)%nat -> (0<k<q)%nat ->
 RobRecover.live (fst(s k)) n -> delayed s q n u k -> unallocated s k q n.
Proof.
 intros L N K V D p P. destruct (Nat.eq_dec p k) as [->|B];[|apply D;lia].
 exact (NpcDeepLifeWindow.occupied init env s k n (prefix _ _ _ _ (S k) L ltac:(lia)) (proj1 K) V N).
Qed.
Theorem intact init env s j :
 DutTrace.legal init env s j -> history env s j ->
 forall k n u,(0<k<=j)%nat -> (n<128)%nat -> (u<6)%nat ->
 flag (fst(s k)) (emit u)=true -> tag (fst(s k)) u=Z.of_nat n ->
 powered (env k)=true -> (k=j -> safe s k n u) ->
 fresh s k u /\ RobRecover.live (fst(s k)) n /\ Z.testbit (RobIndex.phy_pending (fst(s k)) n) 0=true.
Proof.
 intros L [O [R D]] k. induction k as [k IH] using (well_founded_induction lt_wf).
 intros n u K N U E Y P G.
 apply (before init env s k u n (prefix _ _ _ _ k L (proj2 K)) (proj1 K) U N E Y P).
 - intros q v t m Q. apply O. lia.
 - destruct (Nat.eq_dec k j);[auto|exact (R k n u ltac:(lia) N U E Y P)].
 - intros q l Q B V X. pose proof (prefix _ _ _ _ q L ltac:(lia)) as M.
   destruct (StqFastTypeQBHeldAll.origin _ _ _ _ _ _ M (proj1 Q) B V X) as [v [A W]].
   pose proof A as [T [F [Z H]]].
   pose proof (power init env s v (prefix _ _ _ _ v M ltac:(lia)) (H v ltac:(lia))) as P0.
   destruct (IH v ltac:(lia) n l ltac:(lia) N B F Z P0 ltac:(intros;lia)) as [Fr [Liv Pend]].
   pose proof (D q n l v ltac:(lia) N B V X A W Liv Pend) as Del.
   exists v. split;[|lia]. split;[lia|]. exact (conj B (conj F (conj Z (conj Fr (extend _ _ _ _ _ _ _ M N T Liv Del))))).
Qed.
Theorem issued init env s j n u :
 DutTrace.legal init env s j -> history env s j -> (0<j)%nat -> (n<128)%nat -> (u<6)%nat ->
 WbRob.enabled (fst(s j)) (win u)=true -> WbRob.rob_idx (fst(s j)) (win u)=Z.of_nat n ->
 exists k, emission s j n k u /\ (k<j)%nat /\ StqFastTypeQBHeldDest.dest (fst(s k)) u=WbRob.regtag (fst(s j)) (win u).
Proof.
 intros L G J N U E Y.
 destruct (StqFastTypeQBHeldAll.origin _ _ _ _ _ _ L J U E Y) as [v [A W]].
 pose proof A as [T [F [Z H]]].
 pose proof (power init env s v (prefix _ _ _ _ v L ltac:(lia)) (H v ltac:(lia))) as P0.
 destruct (intact _ _ _ _ L G v n u ltac:(lia) N U F Z P0 ltac:(intros;lia)) as [Fr [Liv Pend]].
 pose proof (proj2 (proj2 G) j n u v ltac:(lia) N U E Y A W Liv Pend) as Del.
 exists v. split;[|split;[lia|exact W]]. split;[lia|].
 exact (conj U (conj F (conj Z (conj Fr (extend _ _ _ _ _ _ _ L N T Liv Del))))).
Qed.
End StqFastTypeQBHeldIntact.
