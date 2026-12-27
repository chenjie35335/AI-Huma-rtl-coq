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

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutNpcDeepLdIqLsuPairs.
Import NpcDeepLdIqLsuPairs.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutPipelineWriteSpell HumaDutNpcDeepLdIqRpTarget
 HumaDutStqFastTypeQPlain HumaDutNpcDeepLdKeep.
Import PipelineWriteSpell.

From Huma Require Import HumaDutNpcDeepLdAg HumaDutNpcDeepLdFlush.

From Huma Require Import HumaDutPipelineRetryEntry HumaDutPipelineRetryKept.

From Huma Require Import HumaDutStqFastTypeQBNoKill HumaDutNpcDeepLdIqSources HumaDutNpcDeepLdState.

From Huma Require Import HumaDutPipelineWriteDemand HumaDutNpcDeepLdIqLsuPairs
 HumaDutPipelineRetryEntry.

From Huma Require Import HumaDutPipelineWriteBlackout.
Import PipelineRetryEntry.

From Huma Require Import HumaDutPipelineWriteVolume.
Import PipelineWriteVolume.

From Huma Require Import HumaDutPipelineWriteStart HumaDutPipelineWriteFetch.
Import PipelineWriteStart.

From Huma Require Import HumaDutPipelineWriteStep.
Module PipelineWriteHorizon.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (h u a:nat).
Hypotheses (L:DutTrace.legal init env s h) (N:StqFastTypeQPlain.no_atomic s h)
 (G:flag (fst(s u)) 89879=true) (P:MatchDecodeBus.powered (env u)=true)
 (D:first s u a).
Lemma quiet j i:(0<u /\ u<=j<a+5 /\ j<h)%nat -> (14<=i<18)%nat ->
 MatchDecodeBus.powered (env j)=true -> PipelineRetryEntry.fresh (fst(s j)) i=true ->
 i=17%nat /\ flag (fst(s j)) 177400=true.
Proof.
 intros J I R V. pose proof (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia)) as K.
 destruct (PipelineWriteDemand.ready _ _ _ _ _ K I V) as [B|B];[assumption|].
 assert (M:StqFastTypeQPlain.no_atomic s (S j)) by (intros b c Y;apply N;lia).
 pose proof (proj1 (NpcDeepLdIqRpTarget.held _ _ _ _ _ K M ltac:(lia) I B)) as Q.
 pose proof (NpcDeepLdIqRpTarget.pipe _ _ _ _ _ K M ltac:(lia) I B R) as X.
 set (r:=NpcDeepLdIqLsuPairs.address (fst(s(S j))) i) in *.
 assert (F:~StqFastTypeQBNoKill.steady (fst(s u))) by (intros [A _];congruence).
 assert (W:NpcDeepLdState.busy (fst(s(S u))) r=false).
 { destruct (NpcDeepLdState.busy (fst(s(S u))) r) eqn:Y;[|reflexivity].
   rewrite (NpcDeepLdFlush.clear _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S u) L ltac:(lia)) Q Y) in G. discriminate. }
 assert (Y:NpcDeepLdAg.sent (fst(s(S j))) r=true).
 { unfold NpcDeepLdAg.sent,NpcDeepLdState.busy. unfold NpcDeepLdKeep.state in X. rewrite X. reflexivity. }
 destruct (PipelineWriteBlackout.issued _ _ _ _ u L N P F (S j) r ltac:(lia) Q W Y) as (t&T&A).
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ t K ltac:(lia))) as [d H].
 destruct (NpcDeepLdIqSources.allocated _ _ H _ Q A) as (m&[E _]&_).
 destruct (PipelineWriteFetch.arrived _ _ _ _ _ m (WbRobRetained.prefix _ _ _ _ t K ltac:(lia)) P F ltac:(lia) E) as (b&U&C).
 rewrite (proj2 (proj2 D) b ltac:(lia)) in C. discriminate.
Qed.
Theorem bound i q k p:(14<=i<18 /\ k<=u /\ a+5<p<=h)%nat ->
 PipelineWriteSpell.blocked env s i q k p ->
 exists xs,NoDup xs /\ (a+18<=u+i+List.length xs)%nat /\
 forall j,In j xs -> (u<j<a+5)%nat /\ occupied s j i.
Proof.
 intros T [B [_ [_ X]]]. pose proof (proj1 B) as J. pose proof (proj1 D) as DA.
 pose proof (WbRobRetained.prefix _ _ _ _ (a+5)%nat L ltac:(lia)) as K.
 assert (H:forall b,(u<b<a+5)%nat -> PipelineWriteStep.held s u b).
 { intros b U c l C I V. exact (quiet c l ltac:(lia) I (proj2 (X (S c) ltac:(lia))) V). }
 pose proof (PipelineRetryKept.kept _ _ _ _ i q K ltac:(lia) ltac:(lia) (proj1 (X (a+5)%nat ltac:(lia)))) as W.
 destruct (PipelineWriteStep.count _ _ _ u _ i K ltac:(lia) ltac:(lia) H W) as (xs&O&R&Y).
 exists xs. split;[exact O|]. split;[lia|].
 intros b V. destruct (Y b V) as (M&n&U&Z). split;[exact M|].
 destruct Z as [Z|[E Z]];[left;exists n;auto|right;split;[lia|exact Z]].
Qed.
End Trace.
End PipelineWriteHorizon.
