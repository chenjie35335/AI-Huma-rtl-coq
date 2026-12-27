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

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutWbRobRetained.
From Huma Require Import HumaDutPipelineEpochStep HumaDutLdOwnerUpdate.

From Huma Require Import HumaDutPipelineEpochResident HumaDutPipelineEpochInterval HumaDutPipelineEpochStage
 HumaDutPipelineEpochLaunch HumaDutPipelineEpochCount HumaDutPipelineWriteGap HumaDutNpcDeepLdIqRpTarget
 HumaDutNpcDeepLdKeep HumaDutNpcDeepLdAg HumaDutNpcDeepLdState.
Import PipelineEpochCount.
Module PipelineEpochGap.
Lemma advanced init env s k q :
 DutTrace.legal init env s (S k) -> StqFastTypeQPlain.no_atomic s (S k) ->
 (0<k)%nat -> 0<=q<64 -> MatchDecodeBus.powered (env k)=true ->
 PipelineEpochStep.launch (fst(s k)) q=true -> NpcDeepLdAg.sent (fst(s(S k))) q=true.
Proof.
 intros L N K Q P V. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (PipelineEpochStage.target _ _ _ _ _ L Q (PipelineEpochLaunch.unflushed _ _ _ H Q V)
   (PipelineEpochLaunch.source _ _ _ H Q V)) as (i&I&W&B).
 pose proof (NpcDeepLdIqRpTarget.pipe _ _ _ _ _ L N K I W P) as X.
 rewrite B in X. unfold NpcDeepLdKeep.state in X. unfold NpcDeepLdAg.sent,NpcDeepLdState.busy.
 rewrite X. reflexivity.
Qed.
Lemma spacing init env s k q :
 DutTrace.legal init env s (S(S k)) -> StqFastTypeQPlain.no_atomic s (S(S k)) ->
 (0<k)%nat -> 0<=q<64 -> MatchDecodeBus.powered (env k)=true -> MatchDecodeBus.powered (env (S k))=true ->
 pulse (fst(s k)) q+pulse (fst(s(S k))) q<=1.
Proof.
 intros L N K Q P R.
 pose proof (DutEdge.previous _ _ _ _ L) as F.
 assert (U:StqFastTypeQPlain.no_atomic s (S k)) by (intros a b W;apply N;lia).
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ F)) as [d H].
 destruct (Frame.at_edge _ _ _ _ F) as [e G].
 unfold pulse. destruct (PipelineEpochStep.launch (fst(s k)) q) eqn:V.
 - pose proof (PipelineEpochLaunch.source _ _ _ H Q V) as X.
   rewrite (PipelineEpochResident.disjoint _ _ _ _ _ F U K Q X).
   destruct (PipelineEpochStage.target _ _ _ _ _ F Q (PipelineEpochLaunch.unflushed _ _ _ H Q V) X)
     as (i&I&W&B).
   destruct (PipelineEpochInterval.idle _ _ _ _ _ _ L N K Q I P W B) as [A T].
   rewrite A. destruct (PipelineEpochStep.launch (fst(s(S k))) q) eqn:Z;[|cbn;lia].
   exfalso. apply T. exact (PipelineEpochLaunch.source _ _ _ G Q Z).
 - destruct (LdOwnerUpdate.allocated (fst(s k)) q) eqn:A.
   + rewrite (PipelineEpochInterval.different _ _ _ _ _ L N K Q P A).
     destruct (PipelineEpochStep.launch (fst(s(S k))) q) eqn:Z;[|cbn;lia].
     pose proof (PipelineWriteGap.delay _ _ _ _ L N q k (S(S k)) Q ltac:(lia) A
       (advanced _ _ _ _ _ L N ltac:(lia) Q R Z)). lia.
   + destruct (PipelineEpochStep.launch (fst(s(S k))) q) eqn:Z.
     * rewrite (PipelineEpochResident.disjoint _ _ _ _ _ L N ltac:(lia) Q
        (PipelineEpochLaunch.source _ _ _ G Q Z));cbn;lia.
     * destruct (LdOwnerUpdate.allocated (fst(s(S k))) q);cbn;lia.
Qed.
Lemma density init env s h q a b :
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h ->
 (0<a<b /\ b<=h)%nat -> 0<=q<64 ->
 (forall t,(a<=t<b)%nat -> MatchDecodeBus.powered (env t)=true) ->
 PipelineEpochStep.launch (fst(s a)) q=true ->
 2*count s q (S a) b-pulse (fst(s(Nat.pred b))) q+1<=Z.of_nat (b-S a).
Proof.
 intros L N T Q R V. induction b as [|b IH];[lia|].
 destruct (Nat.eq_dec a b) as [->|D].
 - assert (B:1<=pulse (fst(s b)) q) by (unfold pulse;rewrite V;destruct (LdOwnerUpdate.allocated _ _);cbn;lia). unfold count. cbn [Nat.pred]. lia.
 - specialize (IH ltac:(lia) ltac:(intros;apply R;lia)).
   destruct b as [|b];[lia|].
   pose proof (spacing _ _ _ _ q (WbRobRetained.prefix _ _ _ _ (S(S b)) L ltac:(lia))
     ltac:(intros x y W;apply N;lia) ltac:(lia) Q (R b ltac:(lia)) (R (S b) ltac:(lia))) as E.
   assert (B:1<=pulse (fst(s a)) q) by (unfold pulse;rewrite V;destruct (LdOwnerUpdate.allocated _ _);cbn;lia).
   unfold count in *. cbn [Nat.pred total] in *. lia.
Qed.
End PipelineEpochGap.
