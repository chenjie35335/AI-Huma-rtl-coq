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

From Huma Require Import HumaDutCsrPathIqOrdered HumaDutCsrPathIqSampled HumaDutStqFastTypeQBOrder
 HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBUnited HumaDutNpcDeepTagUnited.

From Huma Require Import HumaDutRobDoneHistory.

From Huma Require Import HumaDutExDivTrace HumaDutEdge.
From Huma Require Import HumaDutStateNextLocal.
From Huma Require Import HumaDutCsrPathIqOrdered HumaDutCsrPathFreeClaim HumaDutStateNextLocal
 HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBUnited HumaDutWbRobNonzero.
From Huma Require Import HumaDutCsrPathIqMoveReal HumaDutCsrPathIqRatFlow HumaDutCsrPathIqSampled
 HumaDutCsrPathExtraRat HumaDutPrf HumaDutStqDataArch HumaDutRobFlags HumaDutStqFastTypeQBOrder
 HumaDutRobDoneHistory HumaDutNpcDeepTagUnited.

From Huma Require Import HumaDutStqFastTypeQBHeldQuietPool HumaDutRobDonePhysical HumaDutWbRobGeneration.
From Huma Require Import HumaDutStqFastTypeQBHeldQuietOrder HumaDutCsrPathCompletion
 HumaDutStqFastMap HumaDutEdge.

Module StqFastTypeQBHeldQuietRat.
Import WbRobRetained CsrPathIqOrdered CsrPathIqRatFlow StqFastTypeQBOrder.
Section History.
Variables (init:State) (env:nat->State) (s:nat->IFF) (k j i a b q n:nat).
Hypotheses (L:DutTrace.legal init env s k) (N:StqFastTypeQPlain.no_atomic s k)
 (P:StqFastTypeQBUnited.pending env s k)
 (Time:(0<q<=j /\ j<k)%nat) (Interval:forall u,(q<=u<=j)%nat -> ExDivTrace.rst env u=true)
 (Ret:retired s j i) (Orig:WbRobGeneration.origin env s j (RobPhysical.index (fst(s j)) i) a b)
 (A:StateNextLocal.reserved (fst(s q)) n)
 (Late:forall d m,WbRobNonzero.allocated_lane s q n d m -> (a<d \/ a=d /\ b<=m)%nat).
Lemma distinct_lane u h :
 (q<=u<=j)%nat -> younger u h j i -> (h<8)%nat -> CsrPathFreeClaim.alloc (fst(s u)) h=true ->
 recorded_tag (fst(s q)) n<>Prf.preg (fst(s u)) h.
Proof.
 intros U Y H E.
 apply (StqFastTypeQBHeldQuietOrder.apart_lane init env s k L N P q n u h ltac:(lia)
  (Interval q ltac:(lia)) (Interval u U) A E).
 intros d m t l D G. specialize (Late _ _ D).
 pose proof (prefix _ _ _ _ u L ltac:(lia)) as Lu.
 assert (W:retired s u h).
 { destruct u;[lia|]. exact (CsrPathIqSampled.position _ _ _ _ _ Lu H (proj1 (proj1 (andb_true_iff _ _) E))). }
 pose proof (proj1 (NpcDeepTagUnited.maintained _ _ _ _ L N P)) as R.
 destruct (WbRobGeneration.source _ _ _ _ _ Lu
    (RobHistory.resident_source _ _ _ _ _ Lu (proj1 W) ltac:(intros z M;apply R;lia) (proj1 (entry _ _ _ _ _ Lu W)))) as (t0&l0&Y0).
 destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ Lu G (proj1 (CsrPathCompletion.seed _ _ _ _ _ _ _ Lu Y0))) as [-> ->].
 pose proof (CsrPathIqOrdered.dispatch init env s u h j i t0 l0 a b (prefix _ _ _ _ j L ltac:(lia))
   Y W Ret Y0 Orig) as Earlier. unfold younger in Earlier. lia.
Qed.
Lemma clean_lane u : (q<=u<=j)%nat ->
 forall h r,(h<=8)%nat -> (u=j -> h<=i)%nat -> 0<r<32 ->
 recorded_tag (fst(s q)) n<>read s u h r.
Proof.
 induction u as [|u IH];[lia|]. intro U.
 pose proof (prefix _ _ _ _ (S u) L ltac:(lia)) as Lu.
 intro h. induction h as [|h HH]; intros r H T R.
 - change (recorded_tag (fst(s q)) n<>snapshot s (S u) r).
   destruct (Nat.eq_dec q (S u)) as [D|D].
   + assert (Same:snapshot s (S u) r=StqDataArch.tag_at (fst(s(S u))) r).
     { rewrite (StqFastMap.architectural _ _ _ _ _ Lu R),(StateNextLocal.new_tag _ _ _ _ _ Lu R). reflexivity. }
     rewrite Same,<-D. exact (StqFastTypeQBHeldQuietPool.arch init env s k L N P q n r
         ltac:(lia) (Interval q ltac:(lia)) R A).
   + destruct u as [|u];[lia|].
     rewrite (current _ _ _ _ r (DutEdge.previous _ _ _ _ Lu) ltac:(lia)),(Interval (S u) ltac:(lia)).
     exact (IH ltac:(lia) 8%nat r ltac:(lia) ltac:(intro;lia) R).
 - rewrite step. destruct (CsrPathExtraRat.hit _ _ _) eqn:E;[|apply HH;[lia|intro;specialize (T ltac:(assumption));lia|exact R]].
   destruct (proj1 (andb_true_iff _ _) E) as [En _].
   destruct (RobFlags.on (fst(s(S u))) h 87) eqn:M.
   + destruct (CsrPathIqMoveReal.source init env s u Lu ltac:(intros x y W;apply N;lia)
        ltac:(intros x W;apply P;lia) (Interval _ U) h ltac:(lia) En M) as (x&X&Eq).
     rewrite Eq. exact (HH x ltac:(lia) ltac:(intro;specialize (T ltac:(assumption));lia) X).
   + apply (distinct_lane (S u) h U ltac:(unfold younger;lia) ltac:(lia)).
     unfold CsrPathFreeClaim.alloc. rewrite En,M. reflexivity.
Qed.
End History.
Section Backward.
Variables (init:State) (env:nat->State) (s:nat->IFF) (k j i a b q n:nat).
Hypotheses (L:DutTrace.legal init env s k) (N:StqFastTypeQPlain.no_atomic s k)
 (P:StqFastTypeQBUnited.pending env s k)
 (Time:(0<q<=j /\ j<k)%nat) (Interval:forall u,(q<=u<=j)%nat -> ExDivTrace.rst env u=true)
 (Ret:retired s j i) (Orig:WbRobGeneration.origin env s j (RobPhysical.index (fst(s j)) i) a b)
 (A:StateNextLocal.reserved (fst(s q)) n)
 (Late:forall d m,WbRobNonzero.allocated_lane s q n d m -> (a<d)%nat).
Lemma distinct u h :
 (q<=u<=j)%nat -> younger u h j i -> (h<8)%nat -> CsrPathFreeClaim.alloc (fst(s u)) h=true ->
 recorded_tag (fst(s q)) n<>Prf.preg (fst(s u)) h.
Proof. exact (distinct_lane _ _ _ _ _ _ _ _ _ _ L N P Time Interval Ret Orig A (fun d m W=>or_introl (Late d m W)) u h). Qed.
Lemma clean u : (q<=u<=j)%nat ->
 forall h r,(h<=8)%nat -> (u=j -> h<=i)%nat -> 0<r<32 ->
 recorded_tag (fst(s q)) n<>read s u h r.
Proof. exact (clean_lane _ _ _ _ _ _ _ _ _ _ L N P Time Interval Ret Orig A (fun d m W=>or_introl (Late d m W)) u). Qed.
End Backward.
End StqFastTypeQBHeldQuietRat.
