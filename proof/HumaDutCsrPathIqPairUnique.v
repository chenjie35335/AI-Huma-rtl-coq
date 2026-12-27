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

From Huma Require Import HumaDutWbRobRetained HumaDutNpcDeepTagUnited.
Import WbRobRetained.
From Huma Require Import HumaDutStateNextLocal.
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutExDivTrace.

From Huma Require Import HumaDutCsrPathIqPairSource HumaDutFrontRetired HumaDutWbRobEdge.
From Huma Require Import HumaDutCsrPathIqPairJoin.
Module CsrPathIqPairUnique.
Import CsrPathIqPairSource.
Theorem pair init env s k j u n m :
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k -> (0<j<=u /\ u<k /\ u<=S(S j))%nat ->
 ExDivTrace.rst env j=true -> ExDivTrace.rst env u=true ->
 owns env s j n -> owns env s u m ->
 recorded_tag (fst(s j)) n=recorded_tag (fst(s u)) m ->
 n=m /\ unallocated s j u n.
Proof.
 intros L N J R Ru A B Eq.
 pose proof (FrontRetired.pending _ _ _ _ L N) as P.
 pose proof (proj1 (NpcDeepTagUnited.maintained _ _ _ _ L N P)) as D.
 destruct (source _ _ _ _ _ (prefix _ _ _ _ j L ltac:(lia)) ltac:(intros z X;apply D;lia) ltac:(lia) A) as (p&l&h&H).
 destruct (source _ _ _ _ _ (prefix _ _ _ _ u L ltac:(lia)) ltac:(intros z X;apply D;lia) ltac:(lia) B) as (y&c&r&K).
 pose proof K as [(t&d&Y&Sa&_) _]. pose proof (proj1 (proj1 Y)) as Time. pose proof (proj1 Sa) as Pos.
 rewrite Eq in H.
 exact (CsrPathIqPairJoin.join init env s k j u n m p l h y c r _ L N P ltac:(lia)
    R Ru Eq eq_refl (proj1 (proj2 B)) H K).
Qed.
Theorem next init env s k j n m:
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k -> (0<j /\ S j<k)%nat ->
 ExDivTrace.rst env j=true -> ExDivTrace.rst env (S j)=true ->
 StateNextLocal.reserved (fst(s j)) n -> StateNextLocal.reserved (fst(s(S j))) m ->
 recorded_tag (fst(s j)) n=recorded_tag (fst(s(S j))) m ->
 n=m /\ WbRobEdge.replaced (fst(s j)) n=false.
Proof.
 intros L N J R Ru A B E. destruct (pair init env s k j (S j) n m L N ltac:(lia) R Ru
   (active _ _ _ _ A) (active _ _ _ _ B) E) as [D U]. exact (conj D (U j ltac:(lia))).
Qed.
Theorem unique init env s k j n:
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k -> (0<j<k)%nat ->
 ExDivTrace.rst env j=true -> owns env s j n ->
 forall m,StateNextLocal.active (fst(s j)) m -> recorded_tag (fst(s j)) m=recorded_tag (fst(s j)) n -> m=n.
Proof.
 intros L N J R A m B E.
 assert (M:StateNextLocal.reserved (fst(s j)) m) by (split;[exact B|rewrite E;exact (proj1 (proj2 A))]).
 exact (proj1 (pair init env s k j j m n L N ltac:(lia) R R (active _ _ _ _ M) A E)).
Qed.
End CsrPathIqPairUnique.
