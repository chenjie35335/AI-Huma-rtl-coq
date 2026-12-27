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
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import ReadZero LoadLogic.

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutNpcDeepLdIqLsuPairs.
Import NpcDeepLdIqLsuPairs.
From Huma Require Import HumaDutPipelineWriteReq.
Import PipelineWriteReq.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutPipelineDcw HumaDutPipelineWriteWinner HumaDutNpcDeepLdIqRpTarget
 HumaDutStqFastTypeQPlain HumaDutNpcDeepLdKeep.

From Huma Require Import HumaDutNpcDeepLdAg HumaDutNpcDeepLdFlush.

From Huma Require Import HumaDutPipelineRetryEntry.

From Huma Require Import HumaDutNpcDeepLdState.

From Huma Require Import HumaDutStq.

From Huma Require Import HumaDutPipelineWriteDemand HumaDutNpcDeepLdIqLsuPairs
 HumaDutPipelineRetryEntry.

Import PipelineRetryEntry.

From Huma Require Import HumaDutPipelineWriteStart.
Import PipelineWriteStart.
From Huma Require Import HumaDutPipelineWriteRoute.
Import PipelineWriteRoute.
From Huma Require Import HumaDutPipelineWriteQuota.
Import PipelineWriteQuota.

From Huma Require Import HumaDutPipelineWriteSurvivor.
Module PipelineWriteOlder.
Import PipelineWriteSurvivor NpcDeepLdIqLsuPairs.
Definition sent (s:nat->IFF) u q j i:=
 flag (fst(s j)) (id (send (row i)))=true /\ valid (fst(s(S j))) i=true /\
 PipelineWriteWinner.code (fst(s(S j))) i=4 /\
 let r:=address (fst(s(S j))) i in
 NpcDeepLdKeep.state (fst(s(S j))) r=2 /\ resident s q u j r.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (h u a:nat) (q:Z).
Hypotheses (L:DutTrace.legal init env s h) (N:StqFastTypeQPlain.no_atomic s h)
 (G:flag (fst(s u)) 236994=true) (P:MatchDecodeBus.powered (env u)=true)
 (D:first s u a) (K:NpcDeepLdFlush.killed (fst(s u)) q=true).
Lemma inject j i:(0<u /\ u<=j<a+5 /\ j<h)%nat -> (14<=i<18)%nat ->
 MatchDecodeBus.powered (env j)=true -> fresh (fst(s j)) i=true ->
 (i=17%nat /\ traffic s j) \/ sent s u q j i.
Proof.
 intros T I W V. pose proof (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia)) as J.
 destruct (Stq.on_trace _ _ _ _ (DutEdge.previous _ _ _ _ J)) as (d&H&U).
 assert (E:(i=17%nat /\ flag (fst(s j)) 177400=true) \/ (i=17%nat -> flag (fst(s j)) 177400=false)).
 { destruct (Nat.eq_dec i 17), (flag (fst(s j)) 177400);intuition. }
 destruct E as [[E F]|E].
 { left. exact (conj E (conj F (outcome _ _ H U F))). }
 right.
 destruct (PipelineWriteDemand.ready _ _ _ _ _ J I V) as [[X Y]|Y];[rewrite (E X) in Y;discriminate|].
 rewrite (PipelineWriteDemand.select _ _ _ H I E) in V.
 assert (M:StqFastTypeQPlain.no_atomic s (S j)) by (intros b c A;apply N;lia).
 pose proof (proj1 (NpcDeepLdIqRpTarget.held _ _ _ _ _ J M ltac:(lia) I Y)) as R.
 pose proof (NpcDeepLdIqRpTarget.pipe _ _ _ _ _ J M ltac:(lia) I Y W) as X.
 refine (conj V (conj Y (conj (PipelineDcw.fired _ _ _ _ _ J I V) (conj X _)))).
 refine (old _ _ _ _ _ _ _ L N G P D K j _ T R _).
 unfold NpcDeepLdAg.sent,NpcDeepLdState.busy. unfold NpcDeepLdKeep.state in X. rewrite X. reflexivity.
Qed.
End Trace.
End PipelineWriteOlder.
