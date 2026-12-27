From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

Import Bus.
From Huma Require Import HumaDutDest.
From Huma Require Import HumaDutStateNextCondition.

From Huma Require Import HumaDutWbRobRetained.
From Huma Require Import HumaDutRobFlags.
From Huma Require Import HumaDutRobDoneHistory.

From Huma Require Import HumaDutReclaim.

From Huma Require Import HumaDutRobDoneSpan.

From Huma Require Import HumaDutStateNextCondition.
From Huma Require Import HumaDutCsrPathIqVersionWriter HumaDutStqFastTypeQBDSample
 HumaDutStqFastTypeQBOrigin.
From Huma Require Import HumaDutCsrPathIqOrdered HumaDutCsrPathIqCommit HumaDutCsrPathIqRatWriter
 HumaDutCsrPathOldRelease HumaDutCsrPathOldLookup HumaDutSpecMap HumaDutStqFastTypeQBDSample
 HumaDutStqFastTypeQBOrigin HumaDutStateNextPriority HumaDutStateNextCondition.
Module CsrPathIqSampled.
Import CsrPathIqOrdered CsrPathIqVersionWriter WbRobRetained StqFastTypeQBDSample.
Lemma position init env s j i :
 DutTrace.legal init env s (S j) -> (i<8)%nat -> Reclaim.enabled (fst(s(S j))) i=true ->
 retired s (S j) i.
Proof.
 intros L I E. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 unfold Reclaim.enabled in E. rewrite (RobFlags.evaluate _ _ H _ _ I (RobFlags.checked _ I)) in E.
 unfold RobFlags.allowed,RobFlags.retire in E. rewrite !andb_true_iff in E.
 destruct E as [[[[K _] _] _] _]. apply Z.eqb_eq in K.
 split;[lia|exact (proj1 (proj2 (RobSpan.spec _ _ H) i) K)].
Qed.
Lemma sampled init env s j i t m p :
 DutTrace.legal init env s j -> CsrPathOldRelease.launched env s j i t m p ->
 writer env s j i p m /\ SpecMap.hit (fst(s p)) (CsrPathOldLookup.rd (fst(s p)) m) m=true.
Proof.
 intros L [D [W _]]. pose proof (proj1 (proj1 D)) as T. pose proof (proj1 (proj2 D)) as A.
 pose proof (prefix _ _ _ _ (S t) L ltac:(lia)) as U.
 split;[|exact (CsrPathIqCommit.assigned _ _ _ _ _ _ U A W)].
 destruct (StqFastTypeQBOrigin.dispatch _ _ _ _ _ U ltac:(lia) A) as (r&R&_).
 destruct (StqFastTypeQBDSample.held _ _ _ _ _ _ U (proj1 A) R) as (h&G&_).
 assert (p=h).
 { destruct W as (B&_&Y&_&_&F). destruct G as (C&_&X&_&K&_).
   destruct (Nat.lt_trichotomy p h) as [Z|[Z|Z]];[|exact Z|].
   - pose proof (proj2 (F h ltac:(lia))). congruence.
   - pose proof (proj2 (K p ltac:(lia))). congruence. }
 subst h. exists t,r. exact (conj D G).
Qed.
Definition writes env (s:nat->IFF) j i r p m :=
 retired s j i /\ (i<8)%nat /\ StateNextCondition.hit (fst(s j)) r i=true /\ writer env s j i p m.
Lemma witness init env s j i r :
 DutTrace.legal init env s j -> (0<j)%nat -> (i<8)%nat -> 0<r<32 ->
 StateNextCondition.hit (fst(s j)) r i=true ->
 exists p m, writes env s j i r p m /\ SpecMap.hit (fst(s p)) r m=true.
Proof.
 destruct j;[lia|]. intros L J I B X.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof X as E. rewrite (StateNextPriority.hit_ok _ _ H i r I B) in E.
 change (((bitSlice (word (fst(s(S j))) 183667) (Z.of_nat i) (Z.of_nat i+1)=?1) &&
   (Dest.dest (fst(s(S j))) i=?r))=true) in E.
 rewrite (Reclaim.permission _ _ H i I) in E. apply andb_prop in E as [A RD]. apply Z.eqb_eq in RD.
 destruct (CsrPathIqRatWriter.evidence _ _ _ _ _ L I A) as (_&t&m&p&D&Y&_).
 destruct (sampled _ _ _ _ _ _ _ _ L D) as [W Q].
 exists p,m. split;[exact (conj (position _ _ _ _ _ L I A) (conj I (conj X W)))|].
 now rewrite <-RD,Y.
Qed.
Lemma active_front init env s k i p m :
 DutTrace.legal init env s k -> RobHistory.redirects env s k -> frontier s k i ->
 writer env s k i p m -> (0<p<k)%nat /\
 forall j,(p<=j<k)%nat -> word (env j) reset_n_id=1.
Proof.
 intros L G R W. destruct (source_generation_front _ _ _ _ _ _ _ L G R W) as (t&d&[[_ [C _]] _]&B&X&_&_&F&_).
 pose proof W as (t'&d'&[[T _] _]&[U _]).
 split;[lia|]. intros j J. destruct (Nat.lt_ge_cases j (S t)).
 - apply Z.eqb_eq. destruct (Nat.eq_dec j p) as [->|];[exact X|exact (proj1 (F j ltac:(lia)))].
 - unfold word. rewrite (proj2 (proj1 (C j ltac:(lia)))). reflexivity.
Qed.
Lemma active init env s k i p m :
 DutTrace.legal init env s k -> RobHistory.redirects env s k -> retired s k i ->
 writer env s k i p m -> (0<p<k)%nat /\
 forall j,(p<=j<k)%nat -> word (env j) reset_n_id=1.
Proof. intros. eapply (active_front init env s k i p m); eauto using arrived. Qed.
End CsrPathIqSampled.
