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

From Huma Require Import HumaDutWbRobRetained HumaDutStqFastTypeQPlain HumaDutPipelineCoverage
 HumaDutStqFastTypeQBHeldAccount HumaDutStqFastTypeQBHeldWaiting HumaDutStateNextProducer
 HumaDutStateNextLocal.
From Huma Require Import HumaDutCsrPathIqLoadResult.
Module CsrPathIqIssuer.
Import WbRobRetained StateNextProducer StateNextLocal StqFastTypeQBHeldAccount.
Definition loads st := forall a,a<>0 -> forall n z,mem_result st n a z ->
 recorded_tag st n=a.
Definition sufficient (s:nat->IFF) k j :=
 issuer (fst(s j)) \/ (StqFastTypeQPlain.no_atomic s k /\ loads (fst(s j))).
Lemma only st:issuer st -> loads st.
Proof.
 intros I a NZ n z M. pose proof (or_intror M:issued _ _ _ _) as A.
 destruct (I n a z A NZ) as (V&P&E).
 exact E.
Qed.
Lemma memory_at init env s k j a:
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k -> (j<k)%nat ->
 (forall n z,mem_result (fst(s j)) n a z -> recorded_tag (fst(s j)) n=a) ->
 a<>0 -> memory (fst(s j)) a.
Proof.
 intros L N J M Z m v A. pose proof (M m v A) as E.
 exact (conj (conj (CsrPathIqLoadResult.active _ _ _ _ _ _ _ _ L N J A) (fun Q=>Z (eq_trans (eq_sym E) Q))) E).
Qed.
Lemma issue init env s k j:
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k -> (j<k)%nat ->
 loads (fst(s j)) -> issuer (fst(s j)).
Proof.
 intros L N J M n a z I Z.
 destruct (StqFastTypeQBHeldWaiting.writers _ _ _ _ j L (proj2 (PipelineCoverage.combined _ _ _ _ L N)) J a) as [D W].
 pose proof (memory_at _ _ _ _ j a L N J (M a Z) Z) as B.
 destruct (matched _ _ _ _ _ (prefix _ _ _ _ j L ltac:(lia)) Z D W B n z I) as [[[_ P] _] E].
 exact (conj (proj1 P) (conj (proj2 P) E)).
Qed.
Lemma reduce init env s k j:
 DutTrace.legal init env s k -> (j<k)%nat -> sufficient s k j -> issuer (fst(s j)).
Proof. intros L J [U|[N M]];[exact U|exact (issue _ _ _ _ _ L N J M)]. Qed.
End CsrPathIqIssuer.
