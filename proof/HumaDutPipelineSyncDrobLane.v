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

From Huma Require Import HumaDutExLoadMux.
From Huma Require Import HumaDutLdOwnerUpdate HumaDutMatchDecodeBus.
From Huma Require Import HumaDutNpcDeepLdState HumaDutNpcDeepLdFlush.

From Huma Require Import HumaDutNpcDeepLdKeep HumaDutNpcDeepLdIqLsuBack HumaDutMatchDecodeBus.
From Huma Require Import HumaDutNpcDeepLdIqRpLive HumaDutPipelineRpUnique HumaDutPipelineAgState
 HumaDutPipelineL1Unique HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutNpcDeepLdIqRpResident HumaDutNpcDeepLdIqRpAg
 HumaDutNpcDeepLdIqLsuPairs HumaDutNpcDeepLdIqLsuStage.
From Huma Require Import HumaDutNpcDeepLdIqRpIssued.
From Huma Require Import HumaDutPipelineLoadPaSource HumaDutNpcDeepStaTlbLdGate
 HumaDutNpcDeepStaTlbLdArray HumaDutNpcDeepStaTlbLdRead HumaDutNpcDeepStaTlbPins HumaDutLdOwnerRead.
From Huma Require Import HumaDutPipelineAgUnique HumaDutNpcDeepLdIqRpUnique HumaDutNpcDeepLdIqRpPipe HumaDutNpcDeepLdIqLsuTlMux HumaDutPipelineSyncDrobLive HumaDutPipelineSyncDrobCode HumaDutNpcDeepLdIqLsuFault HumaDutPipelineEpochStage HumaDutNpcDeepLdIqLsuHasData HumaDutLoadCore HumaDutReadZero.
Module PipelineSyncDrobLane.
Import NpcDeepLdIqLsuPairs PipelineL1Unique NpcDeepStaTlbLdGate NpcDeepStaTlbLdArray LoadLogic ReadZero.
Lemma distinct init env s k i l q:
 DutTrace.legal init env s (S k) -> StqFastTypeQPlain.no_atomic s (S k) -> (0<k)%nat ->
 (14<=i<18)%nat -> (14<=l<18)%nat ->
 NpcDeepLdIqLsuTlMux.target (fst(s k)) q i=true ->
 NpcDeepLdIqLsuTlMux.target (fst(s k)) q l=true -> i=l.
Proof.
 intros L N K I U V Z.
 destruct (Nat.eq_dec i l) as [->|Ne];[reflexivity|]. exfalso.
 pose proof (DutEdge.previous _ _ _ _ L) as D0.
 pose proof (PipelineAgUnique.separated _ _ _ _ L N K) as A.
 pose proof (NpcDeepLdIqRpUnique.excludes _ _ _ _ D0 ltac:(intros a b T;apply N;lia) K) as R.
 pose proof (NpcDeepLdIqRpUnique.cross _ _ _ _ L N K) as C.
 destruct (Frame.at_edge _ _ _ _ D0) as [d H].
 destruct (PipelineLoadPaSource.source _ _ _ _ H I V) as (p&P&B&M&X&_).
 destruct (PipelineLoadPaSource.source _ _ _ _ H U Z) as (r&Q&D&T&Y&_).
 assert (p<>r) by (intro;subst r;lia).
 set (st:=fst(s k)) in *.

 destruct (lt_dec p 4),(lt_dec r 4).
 - destruct (agu st p ltac:(lia) B), (agu st r ltac:(lia) D). apply (A p r);try lia;try assumption;congruence.
 - destruct (agu st p ltac:(lia) B), (rp st r ltac:(lia) D). apply (C p (r-4)%nat);try lia;try assumption;congruence.
 - destruct (rp st p ltac:(lia) B), (agu st r ltac:(lia) D). apply (C r (p-4)%nat);try lia;try assumption;congruence.
 - destruct (rp st p ltac:(lia) B), (rp st r ltac:(lia) D). apply (R (p-4)%nat (r-4)%nat);try lia;try assumption;congruence.
Qed.

Lemma vacant init env s k l q:
 DutTrace.legal init env s (S k) -> StqFastTypeQPlain.no_atomic s (S k) -> (0<k)%nat ->
 (14<=l<18)%nat -> sent (fst(s k)) l -> row (fst(s k)) l=q ->
 NpcDeepLdKeep.state (fst(s k)) q=2 -> NpcDeepLdIqRpPipe.vacant (fst(s k)) q.
Proof.
 intros L N T I V <- G. pose proof (DutEdge.previous _ _ _ _ L) as D.
 destruct (ExLoadMux.frame _ _ _ _ D) as (d&H&R). set (st:=fst(s k)) in *.
 destruct (PipelineLoadPaSource.source _ _ _ _ H I (target _ _ _ H I V)) as (u&U&A&_&B&_).
 rewrite B in G |- *.
 destruct (lt_dec u 4) as [J|J].
 - destruct (PipelineL1Unique.agu st _ J A) as [M E]. rewrite E in G. unfold st in G.
   rewrite (PipelineAgState.fresh _ _ _ _ _ L N T J M) in G. discriminate.
 - destruct (PipelineL1Unique.rp st u ltac:(lia) A) as [M E].
   pose proof (proj1 (PipelineRpUnique.replay _ _ (u-4)%nat H ltac:(lia) M)) as P.
   pose proof (proj1 (NpcDeepLdIqRpResident.maintained _ _ _ _ D ltac:(intros a b W;apply N;lia) T) (u-4)%nat ltac:(lia) P) as Z.
   rewrite E. exact (proj2 (proj2 Z)).
Qed.
Import NpcDeepLdIqLsuStage.
Theorem launched init env s p i q :
 DutTrace.legal init env s (S p) -> StqFastTypeQPlain.no_atomic s (S p) -> (0<p)%nat ->
 (14<=i<18)%nat -> 0<=q<64 -> sent (fst(s p)) i -> row (fst(s p)) i=q ->
 flag (fst(s p)) (id (fault (line1 i)))=true ->
 NpcDeepLdState.busy (fst(s p)) q=true -> LdOwnerUpdate.allocated (fst(s p)) q=false ->
 NpcDeepLdState.busy (fst(s(S p))) q=true ->
 NpcDeepLdIqLsuPairs.valid (fst(s(S p))) i=true /\ address (fst(s(S p))) i=q /\
 word (fst(s(S p))) (NpcDeepLdIqLsuHasData.status i)=2 /\ NpcDeepLdIqLsuFault.failed (fst(s(S p))) q=true.
Proof.
 intros L N J I Q V Eq F B A U.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (PipelineSyncDrobCode.code _ _ _ H I F) as [Loc X].
 destruct (registers _ _ _ _ _ L I) as (M&T&_).
 pose proof (target _ _ _ H I V) as G. rewrite Eq in G.
 split.
 - rewrite (NpcDeepLdIqLsuPairs.live _ _ _ _ _ L I),X,Z.eqb_refl,andb_true_l.
   unfold index. change (row (fst(s p)) i=q) in Eq. unfold row in Eq. rewrite Eq.
   exact (PipelineEpochStage.survives _ _ _ H Q (PipelineSyncDrobLive.live _ _ _ _ _ L Q B A U)).
 - split;[unfold address;rewrite M;exact Eq|]. split;[congruence|].
   apply Bool.not_false_iff_true. intro Bad.
   pose proof (proj2 (NpcDeepLdIqLsuFault.step _ _ _ _ _ L Q A Bad)) as Z.
   assert (Higher:forall l,(i<l<18)%nat -> NpcDeepLdIqLsuTlMux.target (fst(s p)) q l=false).
   { intros l B0. apply not_true_iff_false. intro G0. pose proof (distinct _ _ _ _ i l q L N J I ltac:(lia) G G0). lia. }
   rewrite (NpcDeepLdIqLsuTlMux.last _ _ _ H Q _ I G F Higher) in Z. discriminate.
Qed.
End PipelineSyncDrobLane.
