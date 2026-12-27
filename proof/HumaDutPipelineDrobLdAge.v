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
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutNpcDeepLdSample HumaDutWbRobRetained.
Import WbRobRetained.
From Huma Require Import HumaDutStqWrite HumaDutNpcDeepLdArrival HumaDutLdOwnerHistory.
Import NpcDeepLdSample.
From Huma Require Import HumaDutNpcDeepLdWindow HumaDutStqFastTypeQPlain.
Import NpcDeepLdWindow NpcDeepLdArrival.
From Huma Require Import HumaDutNpcDeepLdIqUnique.

From Huma Require Import HumaDutNpcDeepLdIqGuard.
Import StqWrite LdOwnerHistory NpcDeepLdIqGuard.

From Huma Require Import HumaDutWbRobNonzero.

Import WbRobRetained NpcDeepLdWindow.

From Huma Require Import HumaDutNpcDeepLdIqActiveAge HumaDutNpcDeepLdIqRelease
 HumaDutNpcDeepLdIqReturn HumaDutPipelineJoint HumaDutPipelineCoverage HumaDutLdOwnerHistory.
From Huma Require Import HumaDutExLoadLast HumaDutExLoadResolve.

From Huma Require Import HumaDutExLoadAgHistory HumaDutExLoadOrigin HumaDutExLoadObserver.

From Huma Require Import HumaDutPipelineLoadAgDecode HumaDutPipelineLoadAgLatch HumaDutPipelineAgPacket
 HumaDutPipelineLoadPaAccept HumaDutCsrPathFlow HumaDutCsrPathIqRs1 HumaDutExLoadAgIssue
 HumaDutNpcDeepLdIqLsuPort HumaDutNpcDeepLdAg HumaDutExLoadAgHistory HumaDutExLoadAgFinal HumaDutNpcDeepLdSample.
From Huma Require Import HumaDutNpcDeepLdIqAgAge HumaDutNpcDeepLdIqLsuBack HumaDutNpcDeepLdArrival.
From Huma Require Import HumaDutNpcDeepSrcFlow.
From Huma Require Import HumaDutLdOwnerRead HumaDutWbRobGeneration HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutLdOwnerUpdate HumaDutWbRobEdge.
From Huma Require Import HumaDutPipelineDrobLd HumaDutNpcDeepStaTlbLdLive HumaDutNpcDeepStaTlbOwner HumaDutNpcDeepStaTlbPins HumaDutNpcDeepLdIqLsuFault HumaDutLdOwnerHistory HumaDutNpcDeepLdIqLsuBack.
Module PipelineDrobLdAge.
Lemma alloc init env s j n t m k q:
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 WbRobGeneration.origin env s j n t m -> (S t<k<j)%nat ->
 0<=q<64 -> NpcDeepLdAg.sent (fst(s k)) q=true -> LdOwnerRead.index (fst(s k)) q=Z.of_nat n ->
 NpcDeepLdWindow.span s q k (S t).
Proof.
 intros L B O T Q Sent E.
 assert (Iso:NpcDeepLdIqUnique.isolated s j).
 { apply (NpcDeepLdIqActiveAge.reduce _ _ _ _ L B). apply NpcDeepLdIqRelease.reduce.
   exact (proj2 (NpcDeepLdIqReturn.maintained _ _ _ _ L B
     (PipelineJoint.sufficient _ _ _ _ L B (proj1 (PipelineCoverage.combined _ _ _ _ L B))))). }
 pose proof (NpcDeepLdIqActiveAge.maintained _ _ _ _ _ L B Iso Q) as Active.
 destruct (generation _ _ _ _ q k n L ltac:(lia) Q Active (proj1 (andb_prop _ _ Sent)) E) as (r&W&Live&U).
 pose proof (proj2 (allocation _ _ _ _ _ _ _ (prefix _ _ _ _ k L ltac:(lia)) Q W E)) as Alloc.
 destruct (proj1 (proj1 (WbRobGeneration.packet _ _ _ _ _ _ _ L O))) as [_ [A R]].
 unfold WbRobOwner.allocated in A. pose proof (proj1 W) as V.
 destruct (Nat.lt_trichotomy r (S t)) as [D|[->|D]];[|exact W|].
 - rewrite (U (S t) ltac:(lia)) in A. discriminate A.
 - rewrite (R r ltac:(lia)) in Alloc. discriminate Alloc.
Qed.
Lemma clear init env s j n t m k q:
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 WbRobGeneration.origin env s j n t m -> (S t<k<j)%nat ->
 0<=q<64 -> NpcDeepLdAg.sent (fst(s k)) q=true -> LdOwnerRead.index (fst(s k)) q=Z.of_nat n ->
 (forall p,(S t<p<k)%nat -> NpcDeepStaTlbOwner.avoids (fst(s p)) (Z.of_nat n) NpcDeepStaTlbPins.lanes) ->
 NpcDeepLdIqLsuFault.failed (fst(s k)) q=false.
Proof.
 intros L N O T Q S0 E Avoid.
 pose proof (alloc _ _ _ _ _ _ _ _ _ L N O T Q S0 E) as A.
 pose proof (NpcDeepLdWindow.recent _ _ _ _ A) as R.
 apply LdOwnerHistory.most_recent in R as (U&G&H).
 assert (Eq:forall p,(S t<p<=k)%nat -> LdOwnerRead.index (fst(s p)) q=Z.of_nat n).
 { intros p P. rewrite <-E.
   change (fst (LdOwnerHistory.identity (fst(s p)) q)=fst (LdOwnerHistory.identity (fst(s k)) q)).
   rewrite (LdOwnerHistory.reconstructed _ _ _ _ _ (prefix _ _ _ _ p L ltac:(lia)) Q),
     (LdOwnerHistory.reconstructed _ _ _ _ _ (prefix _ _ _ _ k L ltac:(lia)) Q).
   unfold LdOwnerHistory.provenance. rewrite (NpcDeepLdWindow.recent _ _ _ _ A).
   assert (X:LdOwnerHistory.latest s p q=Some (S t)).
   { apply LdOwnerHistory.most_recent. split;[lia|split;[exact G|intros;apply H;lia]]. }
   now rewrite X. }
 assert (F:forall p,(S t<p<=k)%nat -> NpcDeepLdIqLsuFault.failed (fst(s p)) q=false).
 { intros p [B C]. induction B as [|p B IH].
   - exact (PipelineDrobLd.forward _ _ _ _ _ (prefix _ _ _ _ (S(S t)) L ltac:(lia)) Q (or_introl G) (or_introl G)).
   - pose proof (prefix _ _ _ _ (S p) L ltac:(lia)) as P.
     destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ P)) as [d X].
     refine (PipelineDrobLd.forward _ _ _ _ _ P Q (or_intror _) (or_intror (IH ltac:(lia)))).
     refine (PipelineDrobLd.low _ _ _ X Q _ _).
     + rewrite (Eq p ltac:(lia)). exact (Avoid p ltac:(lia)).
     + intros i I V. exact (proj1 (proj2 (NpcDeepStaTlbLdLive.active _ _ _ _ _ P ltac:(intros x y B0;apply N;lia) ltac:(lia) I V))). }
 exact (F k ltac:(lia)).
Qed.
End PipelineDrobLdAge.
