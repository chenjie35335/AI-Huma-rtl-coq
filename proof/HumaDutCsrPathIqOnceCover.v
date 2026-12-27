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

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutCsrPathIqRatAlign HumaDutCsrPathIqRatCount HumaDutCsrPathIqRatFlow
 HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBUnited HumaDutExDivTrace HumaDutDest.
From Huma Require Import HumaDutCsrPathRefConserve.
From Huma Require Import HumaDutCsrPathIqLimitProtect HumaDutCsrPathIqLimitReach.
From Huma Require Import HumaDutStateNextReusedTag HumaDutGprPermit.

From Huma Require Import HumaDutCsrPathIqOnceBirth.
Module CsrPathIqOnceCover.
Import CsrPathIqOnceBirth CsrPathIqRatCount WbRobRetained.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (k j:nat).
Hypothesis L:DutTrace.legal init env s k.
Hypothesis N:StqFastTypeQPlain.no_atomic s k.
Hypothesis P:StqFastTypeQBUnited.pending env s k.
Hypothesis J:(j<k)%nat.
Hypothesis S0:CsrPathRefConserve.safe env s j.
Lemma facts u:(u<=j)%nat -> ExDivTrace.rst env u=true ->
 (0<u)%nat /\ CsrPathIqLimitProtect.exact_at s u /\ accurate s u.
Proof.
 intros U R. assert (B:(0<u)%nat).
 { destruct u;[|lia]. change (MatchDecodeBus.powered (env O)=true) in R.
   rewrite (GprPermit.reset0 _ _ _ _ L) in R. discriminate. }
 split;[exact B|]. split.
 - exact (CsrPathIqLimitReach.counted _ _ _ _ L N P u ltac:(lia) R ltac:(intros x T;apply S0;lia)).
 - exact (CsrPathIqRatAlign.accurate_at _ _ _ _ u L (or_intror (conj N P)) ltac:(lia) R).
Qed.
Variables (u h:nat) (v:Z).
Hypothesis U:(u<=j)%nat.
Hypothesis I:(h<8)%nat.
Hypothesis V:0<v<128.
Lemma collision q z a x y b:0<=a<128 -> 0<=b<128 -> birth env s q z v a -> birth env s x y v b ->
 active env q u -> silent s q z u h v ->
 (q<=x<=u)%nat -> (q=x -> (z<=y)%nat) -> (x=u -> (y<=h)%nat) ->
 q=x /\ a=b.
Proof.
 intros A B T D R G Q Z Y.
 destruct D as [[E W]|[F [l [Eq K]]]].
 - destruct E as [D E]. assert (q=x) by (destruct (Nat.eq_dec q x);[auto|specialize (R x ltac:(lia));congruence]).
   subst x. split;[reflexivity|]. destruct T as [[[_ T] _]|[[F0 _] _]];[|congruence].
   destruct (a<?95),(b<?95);lia.
 - pose proof (proj1 F) as X.
   destruct (facts x ltac:(lia) X) as (B0&C&M).
   destruct (Nat.eq_dec q x) as [E|E];[destruct (Nat.eq_dec z y) as [Z0|Z0]|].
   { subst x. destruct T as [[[T _] _]|[T [p [EZ W]]]];[congruence|].
     assert (p=l) by lia. subst p.
     destruct W as (_&_&W&_). destruct K as (_&_&K&_). split;congruence. }
   all: assert (A0:between q z u h x l) by (unfold between;destruct K as [K _];lia).
   all: pose proof (CsrPathIqOnceBirth.zero init env s x l q z v a (prefix _ _ _ _ x L ltac:(lia)) ltac:(unfold between in A0;lia)
       ltac:(unfold between in A0;lia) ltac:(unfold between in A0;lia) V A X T ltac:(intros t H;apply R;lia) (truncate _ _ _ _ _ _ _ _ G A0)) as Val.
   all: destruct K as (K&Rel&_&Old).
   all: pose proof (proj1 (proj1 (StateNextReusedTag.on_trace _ _ _ _ l (prefix _ _ _ _ x L ltac:(lia)) K) Rel)) as En.
   all: destruct (M _ K En) as [D0 E0];pose proof (eq_trans (eq_sym (C l ltac:(lia) v V)) Val) as H0.
   all: pose proof (proj2 (positive (CsrPathIqRatFlow.read s x l) v 32) (Dest.dest (fst(s x)) l)
     ltac:(lia) (eq_trans (eq_sym E0) Old));lia.
Qed.
End Run.
End CsrPathIqOnceCover.
