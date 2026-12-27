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

From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutLdOwnerUpdate.
From Huma Require Import HumaDutNpcDeepLdState.

From Huma Require Import HumaDutNpcDeepLdKeep HumaDutNpcDeepLdIqLsuBack HumaDutNpcDeepLdIqRpPipe
 HumaDutPipelineRpFlops.
From Huma Require Import HumaDutPipelineRpNext HumaDutPipelineRpUnique HumaDutPipelineRpMux
 HumaDutPipelineAgState HumaDutPipelineL1Unique HumaDutStqFastTypeQPlain HumaDutNpcDeepLdIqRpSelect.
From Huma Require Import HumaDutPipelineL1Unique.
From Huma Require Import HumaDutPipelineAgPacket HumaDutNpcDeepLdIqLsuBack HumaDutNpcDeepLdIqGuard
 HumaDutNpcDeepLdIqOrigin HumaDutNpcDeepLdArrival HumaDutNpcDeepLdArmed HumaDutNpcDeepLdKeep
 HumaDutStqFastTypeQPlain HumaDutPipelineL1Unique.

From Huma Require Import HumaDutNpcDeepLdIqRpResident HumaDutPipelineEpochResident
 HumaDutPipelineEpochStage HumaDutPipelineEpochLaunch HumaDutPipelineEpochStep
 HumaDutNpcDeepLdIqRpTarget HumaDutNpcDeepLdIqLsuPairs HumaDutMatchDecodeBus.
Module PipelineEpochRest.
Import PipelineRpFlops PipelineRpNext PipelineRpUnique NpcDeepLdKeep.
Import PipelineAgPacket.
Lemma past init env s j i:
 DutTrace.legal init env s (S(S j)) -> StqFastTypeQPlain.no_atomic s (S(S j)) -> (i<4)%nat ->
 PipelineL1Unique.ag (fst(s(S j))) i ->
 let q:=PipelineL1Unique.at_ag (fst(s(S j))) i in (state (fst(s j)) q=0 /\ LdOwnerUpdate.allocated (fst(s j)) q=true) \/ state (fst(s j)) q=1.
Proof.
 intros L N I G.
 pose proof (DutEdge.previous _ _ _ _ L) as D.
 destruct (PipelineAgState.request _ _ _ _ _ D I G) as (Q&R&W).
 set (q:=PipelineL1Unique.at_ag (fst(s(S j))) i) in *.
 assert (A:NpcDeepLdArrival.request env s (S j) q) by (split;[exact R|exists (lane i);exact (conj (belongs _ I) W)]).
 destruct (NpcDeepLdIqOrigin.find _ _ _ _ _ D A) as (k&m&B&H).
 pose proof (NpcDeepLdIqGuard.issued_once _ _ _ _ L (NpcDeepLdIqLsuBack.guards _ _ _ _ L N) (S j) ltac:(lia) _ Q A k m B H) as [_ X].
 destruct X as (u&(T&U&C&V)&Y&Z). destruct (Nat.eq_dec u j) as [->|K].
 - unfold NpcDeepLdState.busy in Y. rewrite negb_false_iff,Z.eqb_eq in Y. left. exact (conj Y C).
 - assert (F:NpcDeepLdArmed.issued env s j q).
   { exists u. split;[|split;[exact Y|intros;apply Z;lia]].
     split;[lia|]. split;[exact U|]. split;[exact C|]. intros a S0;apply V;lia. }
   right. exact (NpcDeepLdArmed.armed _ _ _ _ _ (DutEdge.previous _ _ _ _ D) Q F).
Qed.
Lemma ago init env s j i:
 DutTrace.legal init env s (S(S j)) -> StqFastTypeQPlain.no_atomic s (S(S j)) -> (i<4)%nat ->
 PipelineL1Unique.ag (fst(s(S j))) i ->
 state (fst(s j)) (PipelineL1Unique.at_ag (fst(s(S j))) i)<>2.
Proof.
 intros L N I G X. destruct (past _ _ _ _ _ L N I G) as [[P _]|P];lia.
Qed.
Lemma prior init env s j l :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> (0<j)%nat ->
 (l<4)%nat -> resident (fst(s(S j))) l ->
 let q:=posn (fst(s(S j))) l in
 state (fst(s j)) q=5 \/ NpcDeepLdIqRpPipe.vacant (fst(s j)) q.
Proof.
 intros L N J I V q. destruct (edge _ _ _ _ _ L I V) as [A T].
 pose proof (DutEdge.previous _ _ _ _ L) as D.
 destruct (Frame.at_edge _ _ _ _ D) as [d H].
 set (st:=fst(s j)) in *. unfold q. rewrite (address _ _ _ _ _ L I). fold st.
 destruct (take st l) eqn:F.
 - destruct (PipelineRpMux.decision _ _ l H I F) as (k&K&_&B&E).
   left. rewrite E. exact (proj2 (NpcDeepLdIqRpSelect.ready _ _ H _ K B)).
 - destruct T as [T|T];[|congruence].
   destruct (carried _ _ _ H I T) as (B&C&G).
   pose proof (proj1 (NpcDeepLdIqRpResident.maintained _ _ _ _ D ltac:(intros a b W;apply N;lia) J) l I B) as R.
   right. exact (proj2 (proj2 R)).
Qed.
Lemma suppressed init env s j q i :
 DutTrace.legal init env s (S(S j)) -> StqFastTypeQPlain.no_atomic s (S(S j)) -> (0<j)%nat ->
 (14<=i<18)%nat -> NpcDeepLdIqLsuPairs.valid (fst(s j)) i=true ->
 NpcDeepLdIqLsuPairs.address (fst(s j)) i=q ->
 state (fst(s j)) q=2 -> 0<=q<64 -> PipelineEpochStep.launch (fst(s(S j))) q=false.
Proof.
 intros L N J I V B X Q. destruct (PipelineEpochStep.launch _ _) eqn:F;[|reflexivity]. exfalso.
 pose proof (DutEdge.previous _ _ _ _ L) as D. destruct (Frame.at_edge _ _ _ _ D) as [d H].
 destruct (PipelineEpochLaunch.source _ _ _ H Q F) as (l&A&U&T).
 destruct (PipelineEpochResident.source _ _ _ _ l L A U) as (n&M&P&_&W).
 unfold NpcDeepLdIqLsuPairs.index in W. rewrite T in W.
 set (st:=fst(s(S j))) in *.
 destruct (lt_dec n 4) as [R|R].
 - destruct (PipelineL1Unique.agu st n R P) as [Y Z].
   apply (ago _ _ _ _ _ L N R Y). rewrite W,Z in X. exact X.
 - destruct (PipelineL1Unique.rp st n ltac:(lia) P) as [Y Z].
   destruct (replay _ _ (n-4)%nat H ltac:(lia) Y) as [C _].
   destruct (prior _ _ _ _ (n-4)%nat D ltac:(intros a b G;apply N;lia) J ltac:(lia) C) as [O|O].
   + change (state (fst(s j)) (PipelineL1Unique.at_rp st (n-4)%nat)=5) in O. rewrite W,Z in X. lia.
   + apply (O i I V). rewrite B,W,Z. reflexivity.
Qed.
Theorem skip init env s j q :
 DutTrace.legal init env s (S(S(S j))) -> StqFastTypeQPlain.no_atomic s (S(S(S j))) -> (0<j)%nat ->
 0<=q<64 -> MatchDecodeBus.powered (env j)=true -> PipelineEpochStep.launch (fst(s j)) q=true ->
 PipelineEpochStep.launch (fst(s(S(S j)))) q=false.
Proof.
 intros L N J Q P F. pose proof (DutEdge.previous _ _ _ _ (DutEdge.previous _ _ _ _ L)) as D.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ D)) as [d H].
 destruct (PipelineEpochStage.target _ _ _ _ _ D Q (PipelineEpochLaunch.unflushed _ _ _ H Q F)
   (PipelineEpochLaunch.source _ _ _ H Q F)) as (i&I&V&B).
 pose proof (NpcDeepLdIqRpTarget.pipe _ _ _ _ _ D ltac:(intros a b W;apply N;lia) J I V P) as X.
 rewrite B in X. exact (suppressed _ _ _ _ _ _ L N ltac:(lia) I V B X Q).
Qed.
End PipelineEpochRest.
