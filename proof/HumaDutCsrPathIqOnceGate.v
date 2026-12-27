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

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBUnited HumaDutExDivTrace
 HumaDutPrf.
From Huma Require Import HumaDutCsrPathFreeClaim HumaDutCsrPathRefConserve.
From Huma Require Import HumaDutCsrPathRefGap HumaDutStateNextPoolHistory.
From Huma Require Import HumaDutCsrPathIqMoveReal HumaDutCsrPathMarkerOrigin.

From Huma Require Import HumaDutCsrPathIqOnceBirth HumaDutCsrPathIqOnceCover.
Module CsrPathIqOnceGate.
Import CsrPathIqOnceBirth CsrPathIqOnceCover CsrPathRefGap CsrPathMarkerOrigin WbRobRetained
 StateNextPoolHistory CsrPathFreeClaim.
Definition uses env s j i a q :=
 let v:=Prf.preg (fst(s j)) i in exists p,provenance env s j i v p a /\ last env s a v p q.
Definition before (u h j i:nat) := (u<j \/ (u=j /\ h<i))%nat.
Definition unspent env s j i a q :=
 forall u h,(0<u)%nat -> (h<8)%nat -> before u h j i -> ExDivTrace.rst env u=true ->
 alloc (fst(s u)) h=true -> ~ uses env s u h a q.
Definition proved env s j i :=
 forall u h,(0<u)%nat -> (h<8)%nat -> before u h j i -> ExDivTrace.rst env u=true ->
 alloc (fst(s u)) h=true ->
 let v:=Prf.preg (fst(s u)) h in forall p b x,provenance env s u h v p b ->
 last env s b v p x -> guarded env s x u h v b.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (k j:nat).
Hypothesis L:DutTrace.legal init env s k.
Hypothesis N:StqFastTypeQPlain.no_atomic s k.
Hypothesis P:StqFastTypeQBUnited.pending env s k.
Hypothesis J:(j<k)%nat.
Hypothesis S0:CsrPathRefConserve.safe env s j.
Variables (i q z:nat) (a v:Z).
Hypothesis I:(i<=8)%nat.
Hypothesis Q:(q<j)%nat.
Hypothesis V:0<v<128.
Hypothesis A:0<=a<128.
Hypothesis B:birth env s q z v a.
Hypothesis R:active env q j.
Hypothesis G:proved env s j i.
Hypothesis F:unspent env s j i a q.
Lemma powered_at u h:between q z j i u h -> ExDivTrace.rst env u=true.
Proof.
 unfold between. intro Y. destruct (Nat.eq_dec q u) as [<-|];[|apply R;lia].
 destruct B as [[_ Z]|[X _]];[lia|exact (proj1 X)].
Qed.
Lemma reserved u h:between q z j i u h -> silent s q z u h v ->
 alloc (fst(s u)) h=true -> Prf.preg (fst(s u)) h<>v.
Proof.
 intros Y W E X. pose proof (powered_at u h Y) as Ru. unfold between in Y.
 destruct (facts _ _ _ _ _ L N P J S0 u ltac:(lia) Ru) as (Pos&_).
 destruct u as [|u];[lia|]. pose proof (prefix _ _ _ _ (S u) L ltac:(lia)) as U.
 destruct (assigned _ _ _ _ h U ltac:(lia) E) as (p&b&x&T&Addr&D&K&H).
 assert (M:before (S u) h j i) by (unfold before;lia).
 assert (Ih:(h<8)%nat) by lia.
 pose proof (G _ _ Pos Ih M Ru E _ _ _ D K) as Prev.
 assert (C:active env x (S u)).
 { intros t Z. destruct (Nat.eq_dec t (S u)) as [->|];[exact Ru|apply H;lia]. }
 pose proof (F _ _ Pos Ih M Ru E) as None.
 assert (Taken:uses env s (S u) h b x) by (exists p;auto).
 change (guarded env s x (S u) h (Prf.preg (fst(s(S u))) h) b) in Prev. rewrite X in K,Prev. pose proof (proj1 K) as X0.
 destruct (start _ _ _ _ _ _ _ (prefix _ _ _ _ x U ltac:(lia)) Addr K) as (y&D0).
 pose proof (proj1 (after env s x y (S u) h b v ltac:(lia) ltac:(lia) Addr D0) Prev) as Silent.
 assert (C0:active env q (S u)) by (intros t Z;apply R;lia).
 assert (D1:q=x /\ a=b).
 { destruct (Nat.lt_trichotomy q x) as [L0|[L0|L0]].
   - exact (CsrPathIqOnceCover.collision init env s k j L N P J S0 (S u) h v ltac:(lia) Ih V q z a x y b A Addr B D0
      C0 W ltac:(lia) ltac:(lia) ltac:(lia)).
   - destruct (Nat.le_gt_cases z y) as [Z0|Z0].
     + exact (CsrPathIqOnceCover.collision init env s k j L N P J S0 (S u) h v ltac:(lia) Ih V q z a x y b A Addr B D0
         C0 W ltac:(lia) ltac:(lia) ltac:(lia)).
     + destruct (CsrPathIqOnceCover.collision init env s k j L N P J S0 (S u) h v ltac:(lia) Ih V x y b q z a Addr A D0 B
         C Silent ltac:(lia) ltac:(lia) ltac:(lia));auto.
   - destruct (CsrPathIqOnceCover.collision init env s k j L N P J S0 (S u) h v ltac:(lia) Ih V x y b q z a Addr A D0 B
      C Silent ltac:(lia) ltac:(lia) ltac:(lia));auto. }
 destruct D1 as [-> ->]. contradiction.
Qed.
Theorem intact:guarded env s q j i v a.
Proof.
 apply (proj2 (after _ _ _ _ _ _ _ _ Q I A B)).
 intros u h Y. remember (8*u+h)%nat as t eqn:T. revert u h T Y.
 induction t as [t IH] using lt_wf_ind. intros u h T Y.
 assert (W:silent s q z u h v).
 { intros x y H. refine (IH (8*x+y)%nat _ x y eq_refl _);unfold between in *;lia. }
 pose proof (powered_at _ _ Y) as Ru.
 pose proof (reserved _ _ Y W) as Distinct.
 unfold between in Y.
 destruct (facts _ _ _ _ _ L N P J S0 u ltac:(lia) Ru) as (Pos&C&D).
 destruct u as [|u];[lia|]. pose proof (prefix _ _ _ _ (S u) L ltac:(lia)) as U.
 pose proof (CsrPathIqOnceBirth.zero _ _ _ _ h q z v a U ltac:(lia) ltac:(lia) ltac:(lia) V A Ru B
   ltac:(intros x M;apply R;lia) W) as Zero.
 exact (CsrPathIqMoveReal.inactive _ _ _ _ U ltac:(intros x b M;apply N;lia) ltac:(intros x M;apply P;lia)
    Ru C D v h V ltac:(lia) Zero Distinct).
Qed.
End Run.
End CsrPathIqOnceGate.
