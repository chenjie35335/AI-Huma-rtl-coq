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

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBUnited.

From Huma Require Import HumaDutCsrPathIqOnceRank.

From Huma Require Import HumaDutCsrPathIqRingSlot.

From Huma Require Import HumaDutExDivTrace.
From Huma Require Import HumaDutCsrPathIqLiveHidden HumaDutStateNextLocal HumaDutStateNextWindow
 HumaDutStateNextExclusive.
From Huma Require Import HumaDutCsrPathIqOnceBirth HumaDutCsrPathIqMoveOnly HumaDutCsrPathIqMoveIdle
 HumaDutCsrPathMarkerOrigin HumaDutCsrPathFreeClaim HumaDutCsrPathIqOnceRank
 HumaDutCsrPathIqRingSlot HumaDutStateNextUnique HumaDutStateNextPoolHistory HumaDutStateNextWindow
 HumaDutStateNextExclusive HumaDutStateNextLocal HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBUnited
 HumaDutWbRobNonzero.
From Huma Require Import HumaDutCsrPathRefGap HumaDutPrf.

From Huma Require Import HumaDutStqFastTypeQBHeldQuietPool HumaDutRobDonePhysical.
Module StqFastTypeQBHeldQuietOrder.
Import WbRobRetained StateNextPoolHistory StateNextWindow CsrPathIqOnceBirth CsrPathIqOnceRank StqFastTypeQBHeldQuietPool.
Section History.
Variables (init:State) (env:nat->State) (s:nat->IFF) (k:nat).
Hypotheses (L:DutTrace.legal init env s k) (N:StqFastTypeQPlain.no_atomic s k)
 (P:StqFastTypeQBUnited.pending env s k).
Lemma apart_lane j n u i :
 (0<j<=u /\ u<k /\ i<8)%nat -> ExDivTrace.rst env j=true -> ExDivTrace.rst env u=true ->
 StateNextLocal.reserved (fst(s j)) n -> CsrPathFreeClaim.alloc (fst(s u)) i=true ->
 (forall d m t l, WbRobNonzero.allocated_lane s j n d m ->
 WbRobNonzero.allocated_lane s u (RobPhysical.index (fst(s u)) i) t l -> (t<d \/ t=d /\ l<m)%nat) ->
 recorded_tag (fst(s j)) n<>Prf.preg (fst(s u)) i.
Proof.
 intros J R Ru A E Before Eq.
 pose proof (prefix _ _ _ _ u L ltac:(lia)) as Lu.
 pose proof (prefix _ _ _ _ j L ltac:(lia)) as Lj.
 destruct (CsrPathIqMoveIdle.original _ _ _ _ _ Lj ltac:(lia) A) as (d&m&y&r&D&S0&El&G).
 destruct u as [|u];[lia|].
 destruct (CsrPathMarkerOrigin.assigned _ _ _ _ _ Lu (proj2 (proj2 J)) E) as (p&a&q&Time&B&Pro&Last&T).
 pose proof Pro as (t&l&h&H&Window&Index&Pick&Depth&Addr&Tag).
 pose proof (Before d m t l D H) as O.
 pose proof (proj1 Window) as Y. pose proof (proj1 S0) as Z. pose proof (proj1 (proj1 D)) as K.
 assert (Lt:(p<=y)%nat).
 { destruct (Nat.lt_ge_cases y p);[|lia].
   pose proof (proj1 (proj2 (proj2 Window))) as F.
   rewrite (proj2 (proj2 (proj2 (proj2 (proj2 S0))) p ltac:(lia))) in F.
   discriminate. }
 set (b:=address (fst(s y)) r).
 assert (C:0<=b<128) by (apply Z.mod_pos_bound;lia).
 destruct (latest init env s y b (recorded_tag (fst(s j)) n) (prefix _ _ _ _ y Lj ltac:(lia))
    ltac:(lia) C (eq_sym (proj2 (proj2 (proj2 (proj2 G)))))) as [x X].
 assert (Act:active env x j) by exact (CsrPathIqMoveOnly.interval _ _ _ _ _ _ _ _ _ _ _ Lj R
    (proj1 (proj1 A)) (proj2 A) D (proj2 Z) (proj1 (proj2 S0))
    ltac:(intros v M;exact (proj1 (proj2 (proj2 (proj2 (proj2 S0))) _ M))) X).
 pose proof (free _ _ _ _ L N P j n ltac:(lia) R A d m y r x D S0 El G X) as Sep.
 pose proof (separated _ _ _ _ L N P (S u) ltac:(lia) Ru i ltac:(lia) E p a q Pro Last) as Sep0.
 assert (A1:active env q j) by (intros v V;destruct (Nat.eq_dec v (S u)) as [->|W];[exact Ru|apply T;lia]).
 rewrite <-Eq in Last. assert (Sep1:CsrPathRefGap.guarded env s q (S u) i (recorded_tag (fst(s j)) n) a) by (rewrite Eq;exact Sep0).
 destruct (cell init env s k L N P j (S u) n i _ p a q y b x J R Ru A eq_refl B C Last X ltac:(lia) A1 Act Sep1 Sep) as [-> ->].
 assert (Claim:claim env s (S u) i p b) by (eexists;exact Pro).
 destruct (granted init env s (S u) i p b Lu ltac:(lia) ltac:(lia) E Claim) as (Ret&_&l0&h0&_&_&Wr&_).
 destruct G as (R0&V&Choice&_).
 destruct (Nat.eq_dec p y) as [->|W].
 - destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ y Lj ltac:(lia))) as [e Obs].
   assert (h=r).
   { unfold b,address in Addr.
     pose proof (Z.div_mod (head (fst(s y))+Z.of_nat h) 128 ltac:(lia)).
     pose proof (Z.div_mod (head (fst(s y))+Z.of_nat r) 128 ltac:(lia)). lia. }
   subst h. apply andb_prop in Pick as [Pick _].
   pose proof (StateNextExclusive.same_rank _ _ Obs _ _ _ R0 (proj1 (proj1 (proj2 H))) (proj1 (proj1 (proj2 D))) Pick Choice) as Same.
   subst l. exact (StateNextUnique.consumed init env s y m t d (prefix _ _ _ _ (S d) Lj ltac:(lia))
    ltac:(lia) S0 (proj1 (proj2 H)) (proj1 (proj2 D))).
 - pose proof (CsrPathIqLiveHidden.all init env s (S u) Lu ltac:(intros v w M;apply N;lia)
    ltac:(intros v M;apply P;lia) (S u) i p l0 b Ret Wr Claim
    ltac:(intros v M;lia) ltac:(lia) y ltac:(lia)
    ltac:(intros v M;apply (proj2 (proj2 X));pose proof (proj1 Last);lia)) as Hidden.
   exact (CsrPathIqRingSlot.visible _ b r eq_refl (proj1 V) Hidden).
Qed.
Lemma apart j n u i :
 (0<j<=u /\ u<k /\ i<8)%nat -> ExDivTrace.rst env j=true -> ExDivTrace.rst env u=true ->
 StateNextLocal.reserved (fst(s j)) n -> CsrPathFreeClaim.alloc (fst(s u)) i=true ->
 (forall d m t l, WbRobNonzero.allocated_lane s j n d m ->
 WbRobNonzero.allocated_lane s u (RobPhysical.index (fst(s u)) i) t l -> (t<d)%nat) ->
 recorded_tag (fst(s j)) n<>Prf.preg (fst(s u)) i.
Proof.
 intros J R Ru A E Before.
 refine (apart_lane j n u i J R Ru A E _). intros;left;eauto.
Qed.
End History.
End StqFastTypeQBHeldQuietOrder.
