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

From Huma Require Import HumaDutWbRobRetained HumaDutStateNextPoolHistory HumaDutStateNextWindow
 HumaDutCsrPathIqOnceBirth HumaDutCsrPathIqMoveOnly HumaDutStqFastTypeQPlain
 HumaDutStqFastTypeQBUnited HumaDutCsrPathIqOncePool HumaDutCsrPathIqPtrFinish HumaDutExDivTrace.

From Huma Require Import HumaDutCsrPathIqPairSource.
From Huma Require Import HumaDutCsrPathIqPairSilent HumaDutCsrPathIqOnceCover.
Module CsrPathIqPairCell.
Import WbRobRetained StateNextPoolHistory StateNextWindow CsrPathIqOnceBirth CsrPathIqPairSource.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (k:nat).
Hypothesis L:DutTrace.legal init env s k.
Hypothesis N:StqFastTypeQPlain.no_atomic s k.
Hypothesis P:StqFastTypeQBUnited.pending env s k.
Lemma cell j u n m p l h y c r v q x:
 (0<j<=u /\ u<k /\ y<=j)%nat -> ExDivTrace.rst env j=true -> ExDivTrace.rst env u=true ->
 recorded_tag (fst(s j)) n=v -> recorded_tag (fst(s u)) m=v -> v<>0 ->
 hand env s j n p l h v -> hand env s u m y c r v ->
 last env s (address (fst(s p)) h) v p q -> last env s (address (fst(s y)) r) v y x ->
 q=x /\ address (fst(s p)) h=address (fst(s y)) r.
Proof.
 intros J R Ru T T0 NZ A A0 D E.
 destruct (CsrPathIqPairSilent.protected init env s k j n p l h v q L N P ltac:(lia) R A T NZ D) as (H&V&F).
 destruct (CsrPathIqPairSilent.protected init env s k u m y c r v x L N P ltac:(lia) Ru A0 T0 NZ E) as (I&_&G).
 set (a:=address (fst(s p)) h) in *. set (b:=address (fst(s y)) r) in *.
 assert (B:0<=a<128) by (apply Z.mod_pos_bound;lia).
 assert (C:0<=b<128) by (apply Z.mod_pos_bound;lia).
 pose proof A as [(t&d&Y&Sa&_) _]. pose proof (proj1 (proj1 Y)) as Time. pose proof (proj1 Sa) as Pos.
 pose proof (CsrPathIqOncePool.separated _ _ _ _ L N P (CsrPathIqPtrFinish.once _ _ _ _ L N P)) as separated.
 pose proof (proj1 D) as Q. pose proof (proj1 E) as X.
 destruct (start _ _ _ _ _ _ _ (prefix _ _ _ _ q L ltac:(lia)) B D) as [z Z].
 destruct (start _ _ _ _ _ _ _ (prefix _ _ _ _ x L ltac:(lia)) C E) as [w W].
 pose proof (proj1 (after env s q z j O a _ ltac:(lia) ltac:(lia) B Z) F) as U.
 pose proof (proj1 (after env s x w u O b _ ltac:(lia) ltac:(lia) C W) G) as S0.
 pose proof (CsrPathIqMoveOnly.prior _ _ _ _ L N P j ltac:(lia) ltac:(intros aa hh;apply separated;lia)) as Saf.
 pose proof (CsrPathIqOnceCover.collision init env s k j L N P ltac:(lia) Saf j O v
    ltac:(lia) ltac:(lia) ltac:(lia)) as Col.
 destruct (Nat.lt_ge_cases q x) as [D0|D0].
 - exact (Col q z a x w b B C Z W H ltac:(unfold silent;intros;apply U;unfold between in *;lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 - destruct (Nat.lt_ge_cases x q) as [D1|D1].
   + destruct (Col x w b q z a C B W Z ltac:(intros z0 B0;apply I;lia) ltac:(unfold silent;intros;apply S0;unfold between in *;lia) ltac:(lia) ltac:(lia) ltac:(lia));auto.
   + destruct (Nat.le_gt_cases z w).
     * exact (Col q z a x w b B C Z W H ltac:(unfold silent;intros;apply U;unfold between in *;lia) ltac:(lia) ltac:(lia) ltac:(lia)).
     * destruct (Col x w b q z a C B W Z ltac:(intros z0 B0;apply I;lia) ltac:(unfold silent;intros;apply S0;unfold between in *;lia) ltac:(lia) ltac:(lia) ltac:(lia));auto.
Qed.
End Run.
End CsrPathIqPairCell.
