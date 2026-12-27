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
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutNpcDeepLdIqLsuPairs.
Import NpcDeepLdIqLsuPairs.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutNpcDeepLdIqRpTarget HumaDutStqFastTypeQPlain HumaDutNpcDeepLdKeep.

From Huma Require Import HumaDutLdOwnerUpdate.

From Huma Require Import HumaDutNpcDeepLdAg HumaDutNpcDeepLdFlush.

From Huma Require Import HumaDutPipelineRetryEntry.

From Huma Require Import HumaDutStqFastTypeQBNoKill HumaDutNpcDeepLdIqSources
 HumaDutPipelineWriteGap HumaDutNpcDeepLdState.

From Huma Require Import HumaDutNpcDeepLdFlow HumaDutNpcDeepLdBound HumaDutCsrPathIqLoadPending
 HumaDutNpcDeepLdWindow.

From Huma Require Import HumaDutPipelineWriteCover HumaDutPipelineWriteDemand
 HumaDutNpcDeepLdIqLsuPairs HumaDutPipelineRetryEntry HumaDutNpcDeepLdWindow.

Module PipelineWriteBlackout.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (h u:nat).
Hypotheses (L:DutTrace.legal init env s h) (N:StqFastTypeQPlain.no_atomic s h)
 (P:MatchDecodeBus.powered (env u)=true) (F:~StqFastTypeQBNoKill.steady (fst(s u))).
Lemma issued j r:(u<j<=h)%nat -> 0<=r<64 ->
 NpcDeepLdState.busy (fst(s(S u))) r=false -> NpcDeepLdAg.sent (fst(s j)) r=true ->
 exists t,(u+5<=t /\ t+3<=j)%nat /\ LdOwnerUpdate.allocated (fst(s t)) r=true.
Proof.
 intros J R B V.
 pose proof (WbRobRetained.prefix _ _ _ _ j L ltac:(lia)) as K.
 assert (W:forall b,(0<b<j)%nat -> NpcDeepLdWindow.retains (fst(s b)) (fst(s(S b))) r).
 { intros b E. pose proof (WbRobRetained.prefix _ _ _ _ (S b) K ltac:(lia)) as O.
   destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ O)) as [e G].
   exact (NpcDeepLdFlow.keeps _ _ _ _ r O R (proj2 (CsrPathIqLoadPending.closes _ _ _ _ L N b ltac:(lia) r R))
     (NpcDeepLdBound.response _ _ G r R)). }
 destruct (NpcDeepLdWindow.history _ _ _ _ r K ltac:(lia) R W (proj1 (andb_prop _ _ V))) as (t&E&O&C&S0).
 assert (D:(u<t)%nat).
 { destruct (Nat.lt_trichotomy t u) as [M|[->|M]];[pose proof (proj1 (S0 u ltac:(lia))) as O0| |lia];
   unfold NpcDeepLdWindow.run,NpcDeepLdWindow.present in *;congruence. }
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ t K ltac:(lia))) as [d H].
 destruct (NpcDeepLdIqSources.allocated _ _ H r R C) as (m&[M _]&_).
 exists t. split;[|exact C]. split.
 - exact (PipelineWriteCover.delay _ _ _ _ u L P F t m ltac:(lia) M).
 - exact (PipelineWriteGap.delay _ _ _ _ L N r t j R ltac:(lia) C V).
Qed.
Import NpcDeepLdIqLsuPairs.
Lemma earlier j i:(0<u /\ u<=j<u+7 /\ j<h)%nat -> (14<=i<18)%nat ->
 MatchDecodeBus.powered (env j)=true -> PipelineRetryEntry.fresh (fst(s j)) i=true ->
 (i=17%nat /\ flag (fst(s j)) 177400=true) \/
 let r:=address (fst(s(S j))) i in 0<=r<64 /\ NpcDeepLdState.busy (fst(s(S u))) r=true.
Proof.
 intros J I A V. pose proof (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia)) as K.
 destruct (PipelineWriteDemand.ready _ _ _ _ _ K I V) as [B|B];[left;assumption|right].
 assert (M:StqFastTypeQPlain.no_atomic s (S j)) by (intros b c G;apply N;lia).
 pose proof (proj1 (NpcDeepLdIqRpTarget.held _ _ _ _ _ K M ltac:(lia) I B)) as R.
 pose proof (NpcDeepLdIqRpTarget.pipe _ _ _ _ _ K M ltac:(lia) I B A) as X.
 split;[exact R|]. destruct (NpcDeepLdState.busy (fst(s(S u))) _) eqn:Y;[reflexivity|].
 assert (Q:NpcDeepLdAg.sent (fst(s(S j))) (address (fst(s(S j))) i)=true).
 { unfold NpcDeepLdAg.sent,NpcDeepLdState.busy. unfold NpcDeepLdKeep.state in X. rewrite X. reflexivity. }
 destruct (issued (S j) _ ltac:(lia) R Y Q) as (t&T&_). lia.
Qed.
End Trace.
Lemma isolated init env s j u i:DutTrace.legal init env s (S j) ->
 StqFastTypeQPlain.no_atomic s (S j) -> (0<u /\ u<=j<u+7)%nat ->
 (14<=i<18)%nat -> MatchDecodeBus.powered (env u)=true ->
 MatchDecodeBus.powered (env j)=true -> flag (fst(s u)) 89879=true ->
 PipelineRetryEntry.fresh (fst(s j)) i=true ->
 i=17%nat /\ flag (fst(s j)) 177400=true.
Proof.
 intros L N J I P R G V.
 assert (F:~StqFastTypeQBNoKill.steady (fst(s u))) by (intros [A _];congruence).
 destruct (earlier _ _ _ _ u L N P F j i ltac:(lia) I R V) as [Y|[Q B]];[exact Y|].
 rewrite (NpcDeepLdFlush.clear _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S u) L ltac:(lia)) Q B) in G. discriminate.
Qed.
End PipelineWriteBlackout.
