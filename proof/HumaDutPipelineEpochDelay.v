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
From Huma Require Import HumaDutBus.
Import Bus.

From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutReadZero.

From Huma Require Import HumaDutLdOwnerUpdate.
From Huma Require Import HumaDutNpcDeepLdState HumaDutNpcDeepLdFlush.

From Huma Require Import HumaDutNpcDeepLdKeep HumaDutNpcDeepLdIqLsuBack HumaDutPipelineRpPins
 HumaDutPipelineRpFlops.
From Huma Require Import HumaDutNpcDeepLdIqRpLive HumaDutPipelineRpNext HumaDutPipelineRpUnique
 HumaDutPipelineRpMux HumaDutPipelineL1Unique HumaDutStqFastTypeQPlain HumaDutNpcDeepLdIqRpSelect.
From Huma Require Import HumaDutPipelineL1Unique.
From Huma Require Import HumaDutNpcDeepLdIqLsuBack HumaDutNpcDeepLdKeep HumaDutStqFastTypeQPlain
 HumaDutPipelineL1Unique.

From Huma Require Import HumaDutNpcDeepLdIqRpResident HumaDutPipelineEpochResident
 HumaDutPipelineEpochLaunch HumaDutPipelineEpochStep HumaDutNpcDeepLdIqLsuPairs
 HumaDutMatchDecodeBus.

From Huma Require Import HumaDutPipelineEpochRest HumaDutPipelineEpochNonempty HumaDutPipelineWriteContest
 HumaDutPipelineEpochCount HumaDutPipelineWriteWindow HumaDutPipelineWriteDc HumaDutPipelineWriteFlush.
Module PipelineEpochDelay.
Import ReadZero NpcDeepLdIqRpLive PipelineRpPins PipelineRpFlops PipelineRpNext PipelineRpUnique NpcDeepLdKeep.
Lemma dormant init env s j q :
 DutTrace.legal init env s (S(S j)) -> StqFastTypeQPlain.no_atomic s (S(S j)) -> (0<j)%nat ->
 (state (fst(s j)) q=0 \/ state (fst(s j)) q=3) ->
 LdOwnerUpdate.allocated (fst(s j)) q=false -> 0<=q<64 -> PipelineEpochStep.launch (fst(s(S j))) q=false.
Proof.
 intros L N J X A0 Q. destruct (PipelineEpochStep.launch _ _) eqn:F;[|reflexivity]. exfalso.
 pose proof (DutEdge.previous _ _ _ _ L) as D. destruct (Frame.at_edge _ _ _ _ D) as [d H].
 destruct (PipelineEpochLaunch.source _ _ _ H Q F) as (l&A&U&T).
 destruct (PipelineEpochResident.source _ _ _ _ l L A U) as (n&M&P&_&W).
 unfold NpcDeepLdIqLsuPairs.index in W. rewrite T in W.
 set (st:=fst(s(S j))) in *.
 destruct (lt_dec n 4) as [R|R].
 - destruct (PipelineL1Unique.agu st n R P) as [Y Z].
   destruct (PipelineEpochRest.past _ _ _ _ _ L N R Y) as [[P0 P1]|P0].
     * rewrite W,Z in A0. fold st in P1. rewrite P1 in A0. discriminate.
     * rewrite W,Z in X. fold st in P0. rewrite P0 in X. lia.
 - destruct (PipelineL1Unique.rp st n ltac:(lia) P) as [Y Z].
   destruct (replay _ _ (n-4)%nat H ltac:(lia) Y) as [C _].
   destruct (PipelineRpNext.edge _ _ _ _ (n-4)%nat D ltac:(lia) C) as [Pow Act].
   destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ D)) as [e E].
   rewrite W,Z in X. change (state (fst(s j)) (posn (fst(s(S j))) (n-4)%nat)=0 \/ state (fst(s j)) (posn (fst(s(S j))) (n-4)%nat)=3) in X.
   rewrite (PipelineRpFlops.address _ _ _ _ (n-4)%nat D ltac:(lia)) in X.
   destruct (take (fst(s j)) (n-4)%nat) eqn:Take.
   + destruct (PipelineRpMux.decision _ _ (n-4)%nat E ltac:(lia) Take) as (k&K&_&B0&Eq).
     assert (Z0: state (fst(s j)) (word (fst(s j)) (id (next_addr (n-4)%nat)))=5) by (rewrite Eq;exact (proj2 (NpcDeepLdIqRpSelect.ready _ _ E _ K B0))). lia.
   + destruct Act as [Act|Act];[|congruence].
     destruct (carried _ _ (n-4)%nat E ltac:(lia) Act) as (B0&_).
     pose proof (NpcDeepLdIqRpResident.position _ _ _ _ (DutEdge.previous _ _ _ _ D)
      ltac:(intros a b G;apply N;lia) J (n-4)%nat ltac:(lia) B0) as Y0.
     rewrite Y0 in X. lia.
Qed.
Theorem quiet init env s t q :
 DutTrace.legal init env s (S(S(S(S t)))) -> StqFastTypeQPlain.no_atomic s (S(S(S(S t)))) ->
 (0<t)%nat -> 0<=q<64 -> MatchDecodeBus.powered (env t)=true -> MatchDecodeBus.powered (env (S t))=true ->
 MatchDecodeBus.powered (env (S(S t)))=true -> PipelineEpochStep.launch (fst(s t)) q=true ->
 PipelineWriteDc.returned (fst(s(S t))) q=false ->
 PipelineEpochCount.pulse (fst(s(S(S(S t))))) q=0.
Proof.
 intros L N T Q P R U F E.
 pose proof (DutEdge.previous _ _ _ _ L) as M. pose proof (DutEdge.previous _ _ _ _ M) as D.
 destruct (PipelineEpochNonempty.claim _ _ _ _ _ (DutEdge.previous _ _ _ _ D) T Q P F) as (i&I&C).
 pose proof (PipelineWriteContest.dc _ _ _ _ L N i q (S t) ltac:(lia) Q C) as Y.
 assert (B:LdOwnerUpdate.allocated (fst(s(S t))) q=false).
 { destruct (LdOwnerUpdate.allocated _ _) eqn:A;[|reflexivity].
   pose proof (proj1 (proj1 (NpcDeepLdIqLsuBack.guards _ _ _ _ L N) (S t) ltac:(lia)) q Q A) as Z.
   unfold NpcDeepLdState.busy in Z. rewrite negb_false_iff,Z.eqb_eq in Z. unfold state in Y. lia. }
 pose proof (NpcDeepLdIqRpLive.update _ _ _ _ _ D Q R) as X.
 rewrite (PipelineWriteWindow.waiting _ _ _ _ L N (S t) q ltac:(lia) Q (or_intror Y)
    ltac:(intros [W|W];congruence)) in X.
 pose proof (PipelineEpochNonempty.safe _ _ _ _ _ M ltac:(intros a b W;apply N;lia) T Q P R F) as A.
 assert (V:state (fst(s(S(S t)))) q=0 \/ state (fst(s(S(S t)))) q=3)
   by (rewrite X;destruct (NpcDeepLdFlush.killed _ _);auto).
 unfold PipelineEpochCount.pulse. rewrite (dormant _ _ _ _ _ L N ltac:(lia) V A Q).
 destruct (LdOwnerUpdate.allocated (fst(s(S(S(S t))))) q) eqn:B0;[|reflexivity].
 rewrite (PipelineWriteFlush.quiet _ _ _ _ _ M Q B0) in X.
 rewrite (PipelineEpochNonempty.retained _ _ _ _ _ L N ltac:(lia) Q U (or_introl X)) in B0. discriminate.
Qed.
End PipelineEpochDelay.
