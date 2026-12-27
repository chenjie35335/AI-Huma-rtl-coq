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

From Huma Require Import HumaDutExLoadMux.

From Huma Require Import HumaDutNpcDeepLdIqLsuStage HumaDutNpcDeepLdIqLsuPairs.

From Huma Require Import HumaDutLdOwnerUpdate HumaDutMatchDecodeBus.
From Huma Require Import HumaDutNpcDeepLdState HumaDutNpcDeepLdFlush.

From Huma Require Import HumaDutNpcDeepLdKeep HumaDutNpcDeepLdIqLsuBack HumaDutMatchDecodeBus.
From Huma Require Import HumaDutNpcDeepLdIqRpLive HumaDutPipelineRpUnique HumaDutPipelineAgState
 HumaDutPipelineL1Unique HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutNpcDeepLdIqRpResident HumaDutNpcDeepLdIqLsuPairs
 HumaDutNpcDeepLdIqLsuStage.

From Huma Require Import HumaDutPipelineWriteCool HumaDutNpcDeepLdAg HumaDutNpcDeepLdBound HumaDutCsrPathIqLoadPending
 HumaDutExLoadAgUpdate HumaDutPipelineEpochResident HumaDutNpcDeepLdIqRpTarget HumaDutPipelineWritePower
 HumaDutPipelineWriteDcl HumaDutPipelineWriteHistory HumaDutPipelineWriteInput HumaDutPipelineWriteHold
 HumaDutPipelineWritePort HumaDutPipelineWriteAgain HumaDutWbRobRetained.
Module PipelineEpochInterval.
Import NpcDeepLdKeep NpcDeepLdIqLsuStage NpcDeepLdIqLsuPairs.
Lemma different init env s k q :
 DutTrace.legal init env s (S(S k)) -> StqFastTypeQPlain.no_atomic s (S(S k)) -> (0<k)%nat -> 0<=q<64 ->
 MatchDecodeBus.powered (env k)=true -> LdOwnerUpdate.allocated (fst(s k)) q=true ->
 LdOwnerUpdate.allocated (fst(s(S k))) q=false.
Proof.
 intros L N K Q Power A.
 destruct (LdOwnerUpdate.allocated (fst(s(S k))) q) eqn:B;[|reflexivity].
 pose proof (DutEdge.previous _ _ _ _ L) as F.
 pose proof (PipelineWriteCool.blocked_after _ _ _ _ _ F Q B) as Y.
 pose proof (proj1 (NpcDeepLdIqLsuBack.guards _ _ _ _ L N)) as G.
 pose proof (proj1 (G k ltac:(lia)) q Q A) as U.
 pose proof (proj1 (G (S k) ltac:(lia)) q Q B) as V.
 assert (C:ExLoadAgUpdate.accepted (fst(s k)) q=false).
 { destruct (ExLoadAgUpdate.accepted (fst(s k)) q) eqn:Z;[|reflexivity].
   pose proof (proj2 (CsrPathIqLoadPending.closes _ _ _ _ L N k ltac:(lia) q Q) Z). congruence. }
 destruct (ExLoadMux.frame _ _ _ _ (DutEdge.previous _ _ _ _ F)) as (d&H&R).
 set (st:=fst(s k)) in *.
 assert (D:writing st q=false).
 { destruct (writing st q) eqn:E;[|reflexivity].
   pose proof (NpcDeepLdBound.response d st H q Q E) as X. unfold NpcDeepLdAg.sent in X. rewrite U in X. discriminate. }
 unfold NpcDeepLdState.busy in U,V. rewrite negb_false_iff,Z.eqb_eq in U,V.
 destruct (stable d st q H R Q ltac:(unfold state;lia) D C) as [P E].
 assert (T:NpcDeepLdFlush.replay st q=false).
 { destruct (NpcDeepLdFlush.replay st q) eqn:Z;[|reflexivity].
   pose proof (proj1 (NpcDeepLdFlush.replayed d st H q Q Z)). lia. }
 change (state (fst(s(S k))) q=0) in V.
 rewrite (NpcDeepLdIqRpLive.update _ _ _ _ _ F Q Power) in V.
 unfold NpcDeepLdFlush.value_in in V. fold st in V.
 rewrite T,(proj2 (proj2 (NpcDeepLdFlush.alive_reset d st H _ Q))),P,E,Y,A in V. discriminate.
Qed.
Lemma idle init env s k i q :
 DutTrace.legal init env s (S(S k)) -> StqFastTypeQPlain.no_atomic s (S(S k)) -> (0<k)%nat -> 0<=q<64 ->
 (14<=i<18)%nat -> MatchDecodeBus.powered (env k)=true ->
 valid (fst(s(S k))) i=true -> address (fst(s(S k))) i=q ->
 LdOwnerUpdate.allocated (fst(s(S k))) q=false /\
 ~(exists l,(14<=l<18)%nat /\ pick (fst(s(S k))) 1 (v (line1 l))=1 /\ index (fst(s(S k))) l=q).
Proof.
 intros L N K Q I Power V M.
 pose proof (DutEdge.previous _ _ _ _ L) as D.
 pose proof (NpcDeepLdIqRpTarget.pipe _ _ _ _ _ D ltac:(intros a b W;apply N;lia) K I V Power) as T.
 rewrite M in T. split.
 - destruct (LdOwnerUpdate.allocated (fst(s(S k))) q) eqn:B;[|reflexivity].
   pose proof (proj1 (proj1 (NpcDeepLdIqLsuBack.guards _ _ _ _ L N) (S k) ltac:(lia)) q Q B) as F.
   unfold NpcDeepLdState.busy in F. rewrite negb_false_iff,Z.eqb_eq in F. unfold state in T. lia.
 - intros (l&J&A&B).
   destruct (PipelineEpochResident.source _ _ _ _ l L J A) as (u&U&X&_&Y).
   rewrite B in Y. set (st:=fst(s(S k))) in *.
   destruct (lt_dec u 4) as [Z|Z].
   + destruct (PipelineL1Unique.agu st _ Z X) as [P E].
     pose proof (PipelineAgState.fresh _ _ _ _ _ L N ltac:(lia) Z P) as W. fold st in W. congruence.
   + destruct (PipelineL1Unique.rp st u ltac:(lia) X) as [P E].
     destruct (Frame.at_edge _ _ _ _ D) as [d H].
     pose proof (proj1 (PipelineRpUnique.replay _ _ (u-4)%nat H ltac:(lia) P)) as R.
     pose proof (proj1 (NpcDeepLdIqRpResident.maintained _ _ _ _ D ltac:(intros a b W;apply N;lia) ltac:(lia)) (u-4)%nat ltac:(lia) R) as O.
     change (NpcDeepLdIqRpLive.live st (PipelineL1Unique.at_rp st (u-4)%nat)) in O.
     apply (proj2 (proj2 O) i I V). congruence.
Qed.
Lemma powered init env s j q k i t :
 DutTrace.legal init env s j -> (14<=i<18)%nat ->
 PipelineWriteDcl.returned (fst(s j)) q i -> PipelineWriteHistory.trail s i q k j ->
 (k<=S t<=j)%nat -> MatchDecodeBus.powered (env t)=true.
Proof.
 intros L I E [_ [_ W]] T.
 pose proof (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) as P.
 destruct (Nat.eq_dec (S t) j) as [Y|Y].
 - subst j. destruct (Frame.at_edge _ _ _ _ L) as [d H].
   exact (PipelineWritePower.slot _ _ _ _ _ L I (PipelineWriteAgain.active _ _ _ H I
     (proj1 (PipelineWritePort.previous _ _ _ _ _ _ L I E)))).
 - destruct (W (S t) ltac:(lia)) as [[B _]|[_ [B _]]].
   + exact (proj1 (proj2 (PipelineWriteInput.queued _ _ _ _ _ _ P I
       (proj1 (PipelineWriteHold.verify i I)) B))).
   + exact (PipelineWritePower.slot _ _ _ _ _ P I B).
Qed.
End PipelineEpochInterval.
