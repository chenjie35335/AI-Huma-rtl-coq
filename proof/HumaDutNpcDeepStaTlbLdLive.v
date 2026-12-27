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
Module NpcDeepStaTlbLdLive.
Import NpcDeepStaTlbLdArray NpcDeepStaTlbLdGate NpcDeepLdKeep.
Lemma active init env s t l:DutTrace.legal init env s (S t) ->
 StqFastTypeQPlain.no_atomic s (S t) -> (0<t)%nat -> (14<=l<18)%nat ->
 let st:=fst(s t) in let q:=row st l in sent st l ->
 0<=q<64 /\ pick st 7 (NpcDeepStaTlbPins.rob (lane l))=LdOwnerRead.index st q /\
 (state st q=1 \/ state st q=2).
Proof.
 intros L N T I st q V. pose proof (DutEdge.previous _ _ _ _ L) as D.
 destruct (ExLoadMux.frame _ _ _ _ D) as (d&H&R). fold st in H,R.
 destruct (NpcDeepStaTlbLdRead.read _ _ _ H R I) as [Q X].
 split;[exact Q|]. split;[exact X|].
 destruct (PipelineLoadPaSource.source _ _ _ _ H I (target _ _ _ H I V)) as (u&U&A&_&B&_).
 unfold q. rewrite B.
 destruct (lt_dec u 4) as [J|J].
 - destruct (PipelineL1Unique.agu st _ J A) as [M E]. left. rewrite E.
   exact (PipelineAgState.fresh _ _ _ _ _ L N T J M).
 - destruct (PipelineL1Unique.rp st u ltac:(lia) A) as [M E].
   pose proof (proj1 (PipelineRpUnique.replay _ _ (u-4)%nat H ltac:(lia) M)) as P.
   pose proof (proj1 (NpcDeepLdIqRpResident.maintained _ _ _ _ D ltac:(intros a b W;apply N;lia) T) (u-4)%nat ltac:(lia) P) as Z.
   right. rewrite E. exact (proj1 (proj2 Z)).
Qed.
End NpcDeepStaTlbLdLive.
