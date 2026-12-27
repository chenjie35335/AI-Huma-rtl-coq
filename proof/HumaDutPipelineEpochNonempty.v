From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import Frame.

From Huma Require Import HumaDutLoadCore.

Import LoadLogic.

From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutReadZero.

From Huma Require Import HumaDutExLoadMux.
From Huma Require Import HumaDutLdOwnerUpdate.
From Huma Require Import HumaDutNpcDeepLdState HumaDutNpcDeepLdFlush.

From Huma Require Import HumaDutNpcDeepLdKeep HumaDutNpcDeepLdIqLsuBack.
From Huma Require Import HumaDutNpcDeepLdIqRpLive HumaDutStqFastTypeQPlain.

From Huma Require Import HumaDutNpcDeepLdIqLsuBack HumaDutNpcDeepLdKeep HumaDutStqFastTypeQPlain.

From Huma Require Import HumaDutPipelineEpochStage HumaDutPipelineEpochLaunch
 HumaDutPipelineEpochStep HumaDutNpcDeepLdIqLsuPairs HumaDutNpcDeepLdIqLsuStage
 HumaDutMatchDecodeBus.

From Huma Require Import HumaDutReadRoute HumaDutPipelineEpochTransition HumaDutPipelineEpochWake
 HumaDutPipelineWriteCool HumaDutPipelineWriteContest HumaDutPipelineWriteReq.
From Huma Require Import HumaDutPipelineWriteState.
Module PipelineEpochNonempty.
Import ReadZero NpcDeepLdKeep NpcDeepLdIqLsuStage NpcDeepLdIqLsuPairs.
Lemma claim init env s t q :
 DutTrace.legal init env s (S t) -> (0<t)%nat -> 0<=q<64 ->
 MatchDecodeBus.powered (env t)=true -> PipelineEpochStep.launch (fst(s t)) q=true ->
 exists i,(14<=i<18)%nat /\ PipelineWriteContest.claimed env s i q (S t).
Proof.
 intros L J Q P F. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 pose proof (PipelineEpochStage.survives _ _ _ H Q (PipelineEpochLaunch.unflushed _ _ _ H Q F)) as X.
 rewrite (PipelineEpochLaunch.evaluate _ _ _ H Q),andb_true_iff,PipelineEpochLaunch.exists4 in F.
 destruct F as (_&i&I&G). apply andb_true_iff in G as [A C].
 unfold PipelineEpochLaunch.hit in A. rewrite andb_true_iff,!Z.eqb_eq in A. destruct A as [A B].
 assert (V:valid (fst(s(S t))) i=true).
 { rewrite (live _ _ _ _ i L I). unfold index. now rewrite B,X,A. }
 exists i. split;[exact I|]. split;[lia|]. split;[exact P|]. split.
 - destruct (PipelineWriteReq.checked _ I) as (_&_&_&_&_&_&_&_&_&R&W&Y&_).
   unfold valid in V. rewrite (proj2 (proj2 (registers _ _ _ _ _ L I))) in V.
   cbn [Nat.pred]. rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ R
     (tap_bit _ _ H _ _ _ W) (tap_bit _ _ H _ _ _ Y))),V. exact C.
 - split;[exact V|]. unfold address. rewrite (proj1 (registers _ _ _ _ _ L I)). exact B.
Qed.
Lemma retained init env s t q :
 DutTrace.legal init env s (S(S t)) -> StqFastTypeQPlain.no_atomic s (S(S t)) ->
 (0<t)%nat -> 0<=q<64 -> MatchDecodeBus.powered (env t)=true -> PipelineWriteState.selected (fst(s t)) q ->
 LdOwnerUpdate.allocated (fst(s(S t))) q=false.
Proof.
 intros L N J Q R X. destruct (LdOwnerUpdate.allocated (fst(s(S t))) q) eqn:B;[|reflexivity].
 pose proof (DutEdge.previous _ _ _ _ L) as M. pose proof (DutEdge.previous _ _ _ _ M) as D.
 pose proof (PipelineWriteCool.blocked_after _ _ _ _ _ M Q B) as A.
 pose proof (proj1 (proj1 (NpcDeepLdIqLsuBack.guards _ _ _ _ L N) (S t) ltac:(lia)) q Q B) as Z.
 unfold NpcDeepLdState.busy in Z. rewrite negb_false_iff,Z.eqb_eq in Z.
 change (state (fst(s(S t))) q=0) in Z.
 rewrite (NpcDeepLdIqRpLive.update _ _ _ _ _ M Q R) in Z.
 destruct (ExLoadMux.frame _ _ _ _ D) as (d&H&U).
 destruct (PipelineEpochTransition.selected_in _ _ _ H U Q X) as [Y E].
 destruct (NpcDeepLdFlush.waking (fst(s t)) q) eqn:K.
 - rewrite (proj2 (proj2 (NpcDeepLdFlush.alive_reset _ _ H q Q))) in K.
   exact (False_rect _ (PipelineEpochWake.blocked _ _ _ H U Q A (Y (proj1 (andb_prop _ _ K))) E Z)).
 - unfold NpcDeepLdFlush.value_in in Z. rewrite K,A in Z.
   destruct (NpcDeepLdFlush.replay (fst(s t)) q),(LdOwnerUpdate.allocated (fst(s t)) q) in Z;congruence.
Qed.
Theorem safe init env s t q :
 DutTrace.legal init env s (S(S(S t))) -> StqFastTypeQPlain.no_atomic s (S(S(S t))) ->
 (0<t)%nat -> 0<=q<64 -> MatchDecodeBus.powered (env t)=true -> MatchDecodeBus.powered (env (S t))=true ->
 PipelineEpochStep.launch (fst(s t)) q=true -> LdOwnerUpdate.allocated (fst(s(S(S t)))) q=false.
Proof.
 intros L N J Q P R F. 
 pose proof (DutEdge.previous _ _ _ _ L) as M. pose proof (DutEdge.previous _ _ _ _ M) as D.
 destruct (claim _ _ _ _ _ D J Q P F) as (i&I&C).
 destruct (PipelineWriteContest.dc _ _ _ _ L N i q (S t) ltac:(lia) Q C) as [S0 DC].
 exact (retained _ _ _ _ _ L N ltac:(lia) Q R (or_intror (conj S0 DC))).
Qed.
End PipelineEpochNonempty.
