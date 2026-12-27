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
From Huma Require Import HumaDutEdge.

Import Bus.

From Huma Require Import HumaDutNpcDeepLdIqLsuPairs.

From Huma Require Import HumaDutNpcDeepLdIqLsuBack HumaDutNpcDeepLdIqLsuConsistent
 HumaDutNpcDeepLdIqLsuPriority HumaDutNpcDeepLdIqLsuClean HumaDutPipelineWriteConflict
 HumaDutStqFastTypeQPlain HumaDutWbRobRetained HumaDutStateNextProducer HumaDutCsrPathIqLoadResult
 HumaDutWbRobRetained.
From Huma Require Import HumaDutPipelineL1Rank HumaDutPipelineL1Slots HumaDutPipelineL1Unique
 HumaDutPipelineWriteEvidence HumaDutPipelineWriteWinner HumaDutNpcDeepLdIqLsuTlCheck
 HumaDutNpcDeepLdAg HumaDutLdOwnerRead HumaDutNpcDeepLdKeep.
From Huma Require Import HumaDutPipelineLoadUnique HumaDutPipelineLoadPending
 HumaDutPipelineWriteConflict HumaDutNpcDeepLdIqLsuConsistent.
From Huma Require Import HumaDutPipelineLoadEqual HumaDutExLoadQueue.
From Huma Require Import HumaDutPipelineLoadConsensus HumaDutPipelineStoreResidency
 HumaDutPipelineWriteResource HumaDutPipelineStoreRound HumaDutPipelineStoreWinner
 HumaDutPipelineWriteClass HumaDutPipelineWriteCurrent HumaDutPipelineEpochIssued
 HumaDutPipelineEpochMixed.
From Huma Require Import HumaDutPipelineWriteEvidence.
Module PipelineLoadHazard.
Import NpcDeepLdIqLsuPriority WbRobRetained PipelineLoadEqual PipelineStoreResidency.
Lemma doubled st q : different st q -> PipelineWriteConflict.duplicate st q.
Proof.
 intros (a&b&A&B&D). unfold PipelineWriteConflict.duplicate.
 destruct (inputs st q) as [|r [|r' xs]];[contradiction| |now exists r,r',xs].
 destruct A as [<-|[]]. destruct B as [<-|[]]. contradiction.
Qed.
Definition cause env s q j :=
 pattern s q (S j) /\
 (PipelineStoreWinner.mixed env s q j \/
  (PipelineEpochIssued.confirmed env s q j /\ (52<=S(S j))%nat /\
   ((59<=S(S j))%nat \/ PipelineStoreRound.early s q (S(S j))))).
Theorem replies init env s j q:
 DutTrace.legal init env s (S(S j)) -> StqFastTypeQPlain.no_atomic s (S(S j)) ->
 0<=q<64 -> NpcDeepLdAg.sent (fst(s(S(S j)))) q=true ->
 NpcDeepLdKeep.state (fst(s(S(S j)))) q=9 -> PipelineWriteEvidence.replies (fst(s(S j))) q ->
 cause env s q j.
Proof.
 intros L N Q V B R.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 assert (NA:StqFastTypeQPlain.no_atomic s (S j)) by (intros a b X;apply N;lia).
 pose proof (PipelineWriteResource.reduce _ _ _ _ _ P NA Q
   (PipelineLoadPending.history _ _ _ _ L N (S j) q ltac:(lia) R)) as O.
 split;[exact (necessary _ _ _ _ _ P NA Q O)|].
 destruct (PipelineWriteClass.choose (fst(s(S j))) q) as [(i&l&X)|Y].
 - left. apply (PipelineStoreWinner.select _ _ _ _ _ P).
   exact (PipelineEpochMixed.mixed _ _ _ _ _ _ _ L NA Q B X).
 - right. pose proof (PipelineWriteCurrent.uniform _ _ _ _ _ L Q B Y) as A.
   destruct O as (k0&r0&i0&l0&t&u&_&_&_&_&_&_&_&_&_&W).
   pose proof (PipelineEpochIssued.from_banks _ _ _ _ _ P NA Q W A) as H.
   split;[exact H|]. destruct H as (k&r&i&l&U&X&_).
   exact (PipelineStoreRound.bound _ _ _ _ _ _ _ _ _ P NA Q U X).
Qed.
Theorem trace init env s j q:
 DutTrace.legal init env s (S(S j)) -> StqFastTypeQPlain.no_atomic s (S(S j)) ->
 0<=q<64 -> NpcDeepLdAg.sent (fst(s(S(S j)))) q=true ->
 NpcDeepLdKeep.state (fst(s(S(S j)))) q=9 -> different (fst(s(S(S j)))) q ->
 cause env s q j.
Proof.
 intros L N Q V B D.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 assert (NA:StqFastTypeQPlain.no_atomic s (S j)) by (intros a b X;apply N;lia).
 apply (replies _ _ _ _ _ L N Q V B).
 pose proof (PipelineLoadPending.prior _ _ _ _ L j q ltac:(lia) Q V B) as J.
 pose proof (PipelineLoadUnique.resolve _ _ _ _ _ L Q
   (PipelineLoadPending.exclusive _ _ _ _ L N j q ltac:(lia)) (doubled _ _ D)) as R.
 exact R.
Qed.
Theorem accepts init env s h p n v z:
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> (p<h)%nat ->
 StateNextProducer.mem_result (fst(s p)) n v z ->
 (forall j q,p=S(S j) -> 0<=q<64 -> LdOwnerRead.index (fst(s p)) q=Z.of_nat n ->
  cause env s q j -> ~different (fst(s p)) q) ->
 PipelineLoadConsensus.agrees (fst(s p)) n.
Proof.
 intros L N T M G q Q V X B D.
 pose proof (proj1 (CsrPathIqLoadResult.selected _ _ _ _ _ _ _ _ L N T M)) as P.
 pose proof (proj1 (NpcDeepLdIqLsuClean.recover _ _ _ _ _ _ _ _ _ L N T M Q (proj1 (andb_prop _ _ V)) X)) as F.
 pose proof (prefix _ _ _ _ p L ltac:(lia)) as K.
 assert (A:StqFastTypeQPlain.no_atomic s p) by (intros a b R;apply N;lia).
 destruct (NpcDeepLdIqLsuBack.before _ _ _ _ _ K A P Q V B F) as [j [-> _]].
 exact (G j q eq_refl Q X (trace _ _ _ _ _ K A Q V B D) D).
Qed.
(* Keep the equal-epoch case as a separate obligation: it must not be
   dropped as a consequence of excluding a stale/current pair. *)
Definition incident env s j q :=
 NpcDeepLdAg.sent (fst(s(S(S j)))) q=true /\
 NpcDeepLdKeep.state (fst(s(S(S j)))) q=9 /\
 different (fst(s(S(S j)))) q /\ pattern s q (S j) /\
 PipelineStoreWinner.mixed env s q j.
Definition wraps env s j q :=
 NpcDeepLdAg.sent (fst(s(S(S j)))) q=true /\
 NpcDeepLdKeep.state (fst(s(S(S j)))) q=9 /\
 pattern s q (S j) /\ PipelineEpochIssued.confirmed env s q j /\
 (52<=S(S j))%nat /\ ((59<=S(S j))%nat \/ PipelineStoreRound.early s q (S(S j))).
Definition clean env s h := forall j q,(S(S j)<h)%nat -> 0<=q<64 ->
 ~incident env s j q /\ (wraps env s j q -> ~different (fst(s(S(S j)))) q).
Lemma bounded env s h:(h<=52)%nat ->
 (forall j q,(S(S j)<h)%nat -> 0<=q<64 -> ~incident env s j q) -> clean env s h.
Proof. intros H A j q T Q. split;[exact (A j q T Q)|intros (_&_&_&_&B&_);lia]. Qed.
Lemma protected_clean env s h:protected s (h+2) -> clean env s h.
Proof.
 intros X j q T Q.
 pose proof (excludes s (h+2)%nat (S j) q X ltac:(lia) Q) as A.
 split;[intros (_&_&_&P&_)|intros (_&_&P&_)];contradiction.
Qed.
Theorem safe init env s h p n:
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> clean env s h ->
 (2<=p<h)%nat -> PipelineLoadConsensus.agrees (fst(s p)) n.
Proof.
 intros L N C T q Q V I B D.
 destruct p as [|[|j]];try lia.
 destruct (C j q ltac:(lia) Q) as [A G].
 destruct (trace init env s j q (prefix _ _ _ _ (S(S j)) L ltac:(lia))
   ltac:(intros a b R;apply N;lia) Q V B D) as [U [M|W]].
 - exact (A (conj V (conj B (conj D (conj U M))))).
 - exact (G (conj V (conj B (conj U W))) D).
Qed.
End PipelineLoadHazard.
