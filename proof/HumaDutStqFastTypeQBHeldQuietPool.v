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

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBUnited.

From Huma Require Import HumaDutExDivTrace.
From Huma Require Import HumaDutStateNextLocal HumaDutCsrPathIqOncePool HumaDutCsrPathIqPtrFinish.
From Huma Require Import HumaDutCsrPathIqLiveFinish HumaDutCsrPathIqOncePool
 HumaDutCsrPathIqOnceBirth HumaDutCsrPathIqOnceCover HumaDutCsrPathIqLimitReach
 HumaDutCsrPathIqRatExact HumaDutCsrPathIqMoveOnly HumaDutCsrPathIqPool HumaDutStateNextPoolHistory
 HumaDutStateNextLocal HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBUnited.
From Huma Require Import HumaDutCsrPathRefGap HumaDutStqDataArch.

Module StqFastTypeQBHeldQuietPool.
Import WbRobRetained StateNextPoolHistory CsrPathIqOnceBirth.
Section History.
Variables (init:State) (env:nat->State) (s:nat->IFF) (k:nat).
Hypotheses (L:DutTrace.legal init env s k) (N:StqFastTypeQPlain.no_atomic s k)
 (P:StqFastTypeQBUnited.pending env s k).
Lemma separated : CsrPathIqLimitReach.separated env s k.
Proof. exact (CsrPathIqOncePool.separated _ _ _ _ L N P (CsrPathIqPtrFinish.once _ _ _ _ L N P)). Qed.
Lemma free j n : (0<j<k)%nat -> ExDivTrace.rst env j=true ->
 StateNextLocal.reserved (fst(s j)) n -> CsrPathIqPool.separated env s j n.
Proof.
 intros J R A. exact (CsrPathIqOncePool.reserved _ _ _ _ L N P (CsrPathIqPtrFinish.once _ _ _ _ L N P)
   j n J R A (CsrPathIqLiveFinish.live init env s j n (prefix _ _ _ _ j L ltac:(lia))
   ltac:(intros a b h;apply N;lia) ltac:(intros a h;apply P;lia) A)).
Qed.
Lemma arch j n r : (0<j<k)%nat -> ExDivTrace.rst env j=true -> 0<r<32 ->
 StateNextLocal.reserved (fst(s j)) n ->
 recorded_tag (fst(s j)) n<>StqDataArch.tag_at (fst(s j)) r.
Proof.
 intros J R B A X. pose proof (prefix _ _ _ _ j L ltac:(lia)) as Lj.
 pose proof (proj2 (CsrPathIqPool.empty _ _ _ _ _ Lj (proj1 J) A (free _ _ J R A))) as Z.
 refine (CsrPathIqRatExact.nonzero _ _ _ _ _ Lj (proj1 J) B _ ltac:(rewrite <-X;exact (proj2 A)) _).
 - exact (CsrPathIqLimitReach.history init env s j Lj ltac:(intros a b h;apply N;lia)
   ltac:(intros a h;apply P;lia) ltac:(intros a h;apply separated;lia)).
 - now rewrite <-X.
Qed.
Lemma cell j u n i v p a q y b x :
 (0<j<=u /\ u<k /\ i<8)%nat -> ExDivTrace.rst env j=true -> ExDivTrace.rst env u=true ->
 StateNextLocal.reserved (fst(s j)) n -> recorded_tag (fst(s j)) n=v ->
 0<=a<128 -> 0<=b<128 -> last env s a v p q -> last env s b v y x ->
 (p<j /\ y<j)%nat -> active env q j -> active env x j ->
 CsrPathRefGap.guarded env s q u i v a -> CsrPathRefGap.guarded env s x j O v b ->
 q=x /\ a=b.
Proof.
 intros J R Ru A <- B C D E T H I F G.
 destruct (CsrPathIqPool.empty _ _ _ _ _ (prefix _ _ _ _ j L ltac:(lia)) ltac:(lia) A (free j n ltac:(lia) R A)) as [V _].
 pose proof (proj2 A) as NZ.
 pose proof (proj1 D) as Q. pose proof (proj1 E) as X.
 destruct (start _ _ _ _ _ _ _ (prefix _ _ _ _ q L ltac:(lia)) B D) as [z Z].
 destruct (start _ _ _ _ _ _ _ (prefix _ _ _ _ x L ltac:(lia)) C E) as [w W].
 pose proof (proj1 (after env s q z u i a _ ltac:(lia) ltac:(lia) B Z) F) as U.
 pose proof (proj1 (after env s x w j O b _ ltac:(lia) ltac:(lia) C W) G) as S0.
 pose proof (CsrPathIqMoveOnly.prior _ _ _ _ L N P j ltac:(lia) ltac:(intros aa h;apply separated;lia)) as Saf.
 pose proof (CsrPathIqOnceCover.collision init env s k j L N P ltac:(lia) Saf j O (recorded_tag (fst(s j)) n)
    ltac:(lia) ltac:(lia) ltac:(lia)) as Col.
 destruct (Nat.lt_ge_cases q x) as [D0|D0].
 - exact (Col q z a x w b B C Z W H ltac:(unfold silent;intros;apply U;unfold between in *;lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 - destruct (Nat.lt_ge_cases x q) as [D1|D1].
   + destruct (Col x w b q z a C B W Z I S0 ltac:(lia) ltac:(lia) ltac:(lia));auto.
   + destruct (Nat.le_gt_cases z w).
     * exact (Col q z a x w b B C Z W H ltac:(unfold silent;intros;apply U;unfold between in *;lia) ltac:(lia) ltac:(lia) ltac:(lia)).
     * destruct (Col x w b q z a C B W Z I S0 ltac:(lia) ltac:(lia) ltac:(lia));auto.
Qed.
End History.
End StqFastTypeQBHeldQuietPool.
