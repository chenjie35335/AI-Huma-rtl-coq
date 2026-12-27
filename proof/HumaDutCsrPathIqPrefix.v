From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutGuard.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutEdge.
Import LoadLogic.
From Huma Require Import HumaDutStateNextStep.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutMatchDecodeBus HumaDutRobDoneHistory.

From Huma Require Import HumaDutWbRobCommit.

From Huma Require Import HumaDutSpecCommit.
From Huma Require Import HumaDutStqFastTypeQBLaneOrder HumaDutCsrPathIqVersionWriter.
From Huma Require Import HumaDutCsrPathIqOrdered HumaDutSpecMap.
From Huma Require Import HumaDutCsrPathIqSampled HumaDutSpecAnchor HumaDutSpecTimeline
 HumaDutStateNextStep.
From Huma Require Import HumaDutCsrPathIqPredecessor HumaDutCsrPathMarkerOrigin
 HumaDutStqFastTypeQBNoKill HumaDutRobDoneTally HumaDutStqFastTypeQBLaneOrder
 HumaDutCsrPathFreeOffer.
Module CsrPathIqPrefix.
Import CsrPathIqOrdered CsrPathIqVersionWriter CsrPathIqSampled StateNextStep CsrPathIqPredecessor.
Lemma before init env s p t m :
 DutTrace.legal init env s (S t) -> (m<8)%nat -> RobTally.offer (fst(s(S t))) m=true ->
 (p<=t)%nat -> (forall u,(p<u<=t)%nat -> MatchDecodeBus.take_rename (fst(s u))=false) ->
 forall u,(p<=u<=t)%nat -> StqFastTypeQBNoKill.steady (fst(s u)).
Proof.
 induction t as [|t IH]; intros L M F B Y u U.
 - assert (u=O) by lia. subst u. exact (StqFastTypeQBNoKill.clear_path _ _ _ _ _ L M F).
 - destruct (Nat.eq_dec u (S t)) as [->|X];[exact (StqFastTypeQBNoKill.clear_path _ _ _ _ _ L M F)|].
   pose proof (CsrPathFreeOffer.step _ _ _ _ _ L M F) as A. cbv zeta in A. rewrite (Y (S t) ltac:(lia)) in A.
   exact (IH (DutEdge.previous _ _ _ _ L) M A ltac:(lia) ltac:(intros;apply Y;lia) u ltac:(lia)).
Qed.
Lemma held init env s k i p m :
 DutTrace.legal init env s k -> RobHistory.redirects env s k -> retired s k i ->
 writer env s k i p m ->
 forall q,(p<=q<k)%nat -> flag (fst(s q)) PhysicalGuard.running=true /\ flag (fst(s q)) 89879=false.
Proof.
 intros L D A W q Q.
 pose proof (proj2 (CsrPathIqSampled.active _ _ _ _ _ _ _ L D A W) q Q) as R.
 pose proof (WbRobRetained.prefix _ _ _ _ q L ltac:(lia)) as U.
 split;[exact (WbRobCommit.running _ _ _ _ U (SpecCommit.running _ _ _ _ U R))|].
 destruct (source_generation _ _ _ _ _ _ _ L D A W) as (t&d&[[T [C _]] [G _]]&B&X&Y&_&F&_).
 destruct (Nat.lt_ge_cases q (S t));[|exact (proj1 (proj2 (C q ltac:(lia))))].
 pose proof (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) as P.
 exact (proj1 (before _ _ _ p _ m P (proj1 G) (StqFastTypeQBLaneOrder.active_offer _ _ _ _ _ P G)
    ltac:(lia) ltac:(intros;apply F;lia) q ltac:(lia))).
Qed.
Lemma skipped_front init env s k i p m r q :
 DutTrace.legal init env s k -> RobHistory.redirects env s k -> frontier s k i ->
 writer env s k i p m -> SpecAnchor.final_event env s r (Nat.pred p) q ->
 running env k (S q).
Proof.
 intros L D A W [_ U] x X.
 destruct (Nat.lt_ge_cases x p);[|exact (proj2 (CsrPathIqSampled.active_front _ _ _ _ _ _ _ L D A W) x ltac:(lia))].
 specialize (U x ltac:(lia)). unfold SpecTimeline.event in U.
 destruct (flag _ PhysicalGuard.running) eqn:F;[|discriminate].
 apply Z.eqb_eq. exact (CsrPathMarkerOrigin.powered _ _ _ _ (WbRobRetained.prefix _ _ _ _ x L ltac:(lia)) F).
Qed.
Lemma skipped init env s k i p m r q :
 DutTrace.legal init env s k -> RobHistory.redirects env s k -> retired s k i ->
 writer env s k i p m -> SpecAnchor.final_event env s r (Nat.pred p) q ->
 running env k (S q).
Proof. intros. eapply (skipped_front init env s k i p m r q); eauto using arrived. Qed.
Lemma absent env s r p q x l :
 SpecAnchor.final_event env s r (Nat.pred p) q ->
 (q<x<p)%nat -> (l<8)%nat -> SpecMap.hit (fst(s x)) r l=false.
Proof.
 intros [_ U] X I. specialize (U x ltac:(lia)).
 unfold SpecTimeline.event in U. destruct (flag _ PhysicalGuard.running);[|discriminate].
 destruct (flag _ 89879);[discriminate|]. destruct (flag _ 236994);[discriminate|].
 unfold SpecMap.grant in U. destruct (find _ _) eqn:F;[discriminate|].
 apply (find_none _ _ F l);cbn [newest In];intuition lia.
Qed.
End CsrPathIqPrefix.
