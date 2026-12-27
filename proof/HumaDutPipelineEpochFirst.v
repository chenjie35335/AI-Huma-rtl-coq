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

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutWbRobRetained.
From Huma Require Import HumaDutPipelineEpochStep HumaDutLdOwnerUpdate HumaDutPipelineWriteStampPair.
Import PipelineWriteStampPair.

From Huma Require Import HumaDutPipelineEpochInterval HumaDutPipelineEpochLaunch
 HumaDutPipelineEpochCount.
Import PipelineEpochCount.

From Huma Require Import HumaDutPipelineEpochWrap.
From Huma Require Import HumaDutPipelineEpochTight HumaDutPipelineWriteWindow HumaDutPipelineWriteDc
 HumaDutPipelineWriteContest HumaDutPipelineWriteCool HumaDutNpcDeepLdIqRpLive HumaDutNpcDeepLdIqLsuBack
 HumaDutNpcDeepLdState HumaDutNpcDeepLdKeep HumaDutPipelineEpochResident HumaDutNpcDeepLdIqLsuPairs
 HumaDutNpcDeepLdFlush.
From Huma Require Import HumaDutFrame.
Module PipelineEpochFirst.
Lemma empty init env s h q t :
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h ->
 (0<t<h)%nat -> 0<=q<64 -> NpcDeepLdKeep.state (fst(s t)) q<>0 ->
 LdOwnerUpdate.allocated (fst(s t)) q=false.
Proof.
 intros L N T Q B. destruct (LdOwnerUpdate.allocated _ _) eqn:M;[|reflexivity].
 pose proof (proj1 (proj1 (NpcDeepLdIqLsuBack.guards _ _ _ _ L N) t ltac:(lia)) q Q M) as F.
 unfold NpcDeepLdState.busy in F. rewrite negb_false_iff,Z.eqb_eq in F. contradiction.
Qed.
Lemma after init env s h k q i :
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h ->
 (0<k /\ S k<h /\ 14<=i<18)%nat -> 0<=q<64 ->
 PipelineWriteContest.claimed env s i q k -> MatchDecodeBus.powered (env k)=true ->
 PipelineWriteDc.returned (fst(s k)) q=false ->
 pulse (fst(s k)) q=0 /\ pulse (fst(s(S k))) q=0.
Proof.
 intros L N T Q C P R.
 destruct (PipelineWriteContest.dc _ _ _ _ L N i q k ltac:(lia) Q C) as [D X].
 pose proof (empty _ _ _ _ _ k L N ltac:(lia) Q ltac:(lia)) as A.
 pose proof (PipelineWriteWindow.waiting _ _ _ _ L N k q ltac:(lia) Q
   (or_intror (conj D X)) ltac:(intros [Y|Y];congruence)) as W.
 pose proof (WbRobRetained.prefix _ _ _ _ (S k) L ltac:(lia)) as U.
 pose proof (NpcDeepLdIqRpLive.update _ _ _ _ _ U Q P) as B. rewrite W in B.
 assert (Z:LdOwnerUpdate.allocated (fst(s(S k))) q=false).
 { destruct (LdOwnerUpdate.allocated (fst(s(S k))) q) eqn:E;[|reflexivity].
   rewrite (PipelineWriteCool.blocked_after _ _ _ _ _ U Q E) in B.
   pose proof (empty _ _ _ _ _ (S k) L N ltac:(lia) Q ltac:(lia)). congruence. }
 assert (Y:PipelineEpochStep.launch (fst(s(S k))) q=false).
 { destruct (PipelineEpochStep.launch (fst(s(S k))) q) eqn:E;[|reflexivity].
   destruct (Frame.at_edge _ _ _ _ U) as [d H].
   destruct (PipelineEpochLaunch.source _ _ _ H Q E) as (l&I&V&M).
   pose proof (PipelineEpochResident.occupied _ _ _ _ l
     (WbRobRetained.prefix _ _ _ _ (S(S k)) L ltac:(lia))
     ltac:(intros a b J;apply N;lia) ltac:(lia) I V) as O.
   unfold NpcDeepLdIqLsuPairs.index in O. rewrite M in O.
   destruct (NpcDeepLdFlush.killed _ _);lia. }
 unfold pulse. rewrite A,Z,Y. split;[|reflexivity].
 destruct k as [|k];[lia|]. destruct C as [K [G [S0 [V M]]]].
 pose proof (PipelineEpochInterval.idle _ _ _ _ i q U ltac:(intros a b J;apply N;lia)
   ltac:(lia) Q ltac:(lia) G V M) as [_ J].
 destruct (PipelineEpochStep.launch (fst(s(S k))) q) eqn:E;[|reflexivity]. exfalso;apply J.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S k) L ltac:(lia))) as [d H]. exact (PipelineEpochLaunch.source _ _ _ H Q E).
Qed.
Theorem required init env s j q k r i l :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) ->
 0<=q<64 -> PipelineWriteStampPair.ordered env s q j k r i l ->
 (32<r-k)%nat \/ (r-k=32)%nat /\ PipelineWriteDc.returned (fst(s k)) q=true.
Proof.
 intros L N Q O. destruct (PipelineEpochWrap.elapsed _ _ _ _ _ _ _ _ _ L N Q O) as [(m&R&Z&U) _].
 destruct (lt_dec 32 (r-k)) as [T|T];[left;lia|]. right.
 assert (D:(r-k=32)%nat) by lia. split;[exact D|].
 pose proof (PipelineEpochTight.minimum _ _ _ _ _ _ _ _ _ L N Q O D) as M.
 destruct O as ([I [_ [_ [K J]]]]&X&Y&[B [C _]]&_).
 specialize (M k ltac:(lia)).
 destruct (PipelineWriteDc.returned _ _) eqn:E;[reflexivity|].
 pose proof (PipelineEpochInterval.powered _ _ _ _ _ _ _ k L I X B ltac:(lia)) as P.
 destruct (after init env s (S j) k q i L N ltac:(lia) Q C P E). lia.
Qed.
End PipelineEpochFirst.
