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
From Huma Require Import HumaDutPipelineEpochStep.

From Huma Require Import HumaDutPipelineEpochLaunch.

From Huma Require Import HumaDutNpcDeepLdIqLsuPairs.
From Huma Require Import HumaDutFrame.
From Huma Require Import HumaDutPipelineEpochReply HumaDutPipelineWriteCache HumaDutReadZero
 HumaDutBus.

From Huma Require Import HumaDutPipelineWriteStampSource HumaDutPipelineWriteAgain
 HumaDutStqFastTypeQBHeldFeedback.
Import Bus ReadZero PipelineWriteStampSource PipelineEpochReply.
From Huma Require Import HumaDutPipelineWriteFeedback HumaDutPipelineWriteHandoff
 HumaDutPipelineWriteSilent HumaDutPipelineWriteRsMux HumaDutPipelineWritePort
 HumaDutNpcDeepLdIqS2Grant HumaDutPipelineWriteReq.
From Huma Require Import HumaDutEdge HumaDutPipelineEpochVector HumaDutPipelineEpochLogic HumaDutNpcDeepLdIqLsuStage
 HumaDutNpcDeepLdIqLsuPairs HumaDutNpcDeepLdIqRpIssued.
Module PipelineEpochConcurrent.
Import NpcDeepLdIqLsuStage.
Theorem triggered init env s j q i :
 DutTrace.legal init env s (S j) ->
 0<=q<64 -> (14<=i<18)%nat -> PipelineWriteFeedback.launch (fst(s j)) (fst(s(S j))) i q ->
 PipelineEpochStep.launch (fst(s j)) q=true.
Proof.
 intros L Q I (S0&V&A). destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 unfold NpcDeepLdIqLsuPairs.address in A. rewrite (proj1 (registers _ _ _ _ _ L I)) in A.
 rewrite (NpcDeepLdIqLsuPairs.live _ _ _ _ _ L I) in V. unfold NpcDeepLdIqLsuPairs.index in V.
 rewrite A in V. destruct (andb_prop _ _ V) as [V1 V2].
 rewrite (PipelineEpochLaunch.evaluate _ _ _ H Q). unfold PipelineEpochVector.dead. rewrite (NpcDeepLdIqRpIssued.survives _ _ _ H Q V2).
 rewrite andb_true_l,PipelineEpochLaunch.exists4. exists i. split;[exact I|]. unfold PipelineEpochLogic.both,PipelineEpochLaunch.hit. rewrite V1,A,Z.eqb_refl.
 destruct (PipelineWriteReq.checked _ I) as (_&_&_&_&_&_&_&_&_&C&W&Y&_).
 exact (proj2 (StqFastTypeQBHeldFeedback.high _ _ H _ _ _ C W Y S0)).
Qed.

Lemma busy init env s j q k i t :
 DutTrace.legal init env s (S j) -> 0<=q<64 -> (14<=i<18)%nat ->
 tracked s q j i k -> (k<=S t<S j)%nat ->
 PipelineWriteRsMux.response (fst(s(S t))) q i ->
 PipelineWriteFeedback.launch (fst(s t)) (fst(s(S t))) i q.
Proof.
 intros L Q I [_ W] T (A&B&C&D).
 pose proof (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) as U.
 destruct (Frame.at_edge _ _ _ _ U) as [d H].
 destruct (PipelineEpochReply.route _ _ q i H I (conj A (conj B C))) as [[V Y]|[E [_ Z]]].
 - destruct (PipelineWriteCache.selected _ _ _ H I (PipelineWriteCache.empty _ _ _ _ U) V) as [F G].
   assert (P:PipelineWritePort.packet (word (fst(s(S t))) (id (PipelineWriteCache.slot i))) q)
    by (rewrite <-G,<-Y;exact (conj B C)).
   destruct (PipelineWriteHandoff.source _ _ _ _ _ _ U I
     (conj (PipelineWriteAgain.active _ _ _ H I F) P)) as [_ [[M _]|[M _]]].
   + exact M.
   + destruct (W _ T) as [[[V0 _] _]|[[_ R] _]];[congruence|].
     pose proof (proj2 (PipelineWriteSilent.rejected _ _ _ H I R)). congruence.
 - subst i. exact (proj2 (proj2 (NpcDeepLdIqS2Grant.recovered _ _ _ _ _ U Z))).
Qed.
Lemma isolated init env s j q k i t :
 DutTrace.legal init env s (S j) -> 0<=q<64 -> (14<=i<18)%nat ->
 tracked s q j i k -> (k<=S t<S j)%nat ->
 PipelineWriteRsMux.response (fst(s(S t))) q i ->
 PipelineEpochStep.launch (fst(s t)) q=true.
Proof.
 intros L Q I W T A.
 exact (triggered _ _ _ _ q i (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) Q I
  (busy _ _ _ _ _ _ _ _ L Q I W T A)).
Qed.
End PipelineEpochConcurrent.
