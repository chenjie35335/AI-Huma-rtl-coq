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

From Huma Require Import HumaDutStqFastTypeQBNoKill.

From Huma Require Import HumaDutFrontFlow HumaDutFrontCarryValid HumaDutFrontCount HumaDutIqCount
 HumaDutMatchHold HumaDutMatchFront HumaDutNpcDeepJalIqStop HumaDutNpcDeepJalIqHeld
 HumaDutNpcDeepJalIqTruncate HumaDutNpcDeepJalIbRank HumaDutNpcDeepJalIbQueue
 HumaDutNpcDeepJalIbAgeNext HumaDutNpcDeepJalIbAgeDepth HumaDutNpcDeepJalIbAgeTail
 HumaDutStqFastTypeQBPack.
Import MatchFront.

From Huma Require Import HumaDutPipelineWriteFront HumaDutFrontCountEdge HumaDutIqCountEdge
 HumaDutFrontValid HumaDutNpcDeepJalIbAgePop.
Import PipelineWriteFront.

From Huma Require Import HumaDutPipelineWriteEmpty.
Import PipelineWriteEmpty NpcDeepJalIbAgeDepth NpcDeepJalIbAgeNext.


From Huma Require Import HumaDutPipelineWriteSilence HumaDutMatchPipeEdge HumaDutPipelineWriteFetch
 HumaDutNpcDeepJalFaCache HumaDutNpcDeepJalFaOrder HumaDutStqFastTypeQBDSample HumaDutStqFastTypeQBOrigin HumaDutWbRobRetained.
From Huma Require Import HumaDutCacheReply HumaDutRobDoneEnqueue.
Module PipelineEpochBootQueue.
Lemma reset init env s j:DutTrace.legal init env s (S j) -> MatchDecodeBus.powered (env j)=false ->
 PipelineWriteSilence.quiet (cycle s (S j)).
Proof.
 intros L P. destruct (Frame.at_edge _ _ _ _ L) as [e H].
 pose proof (proj2 (proj2 (transition _ _ _ _ L))) as X0.
 pose proof (proj1 (IqCountEdge.transition _ _ _ _ L)) as X.
 pose proof (proj1 (FrontCountEdge.transition _ _ _ _ L)) as Y.
 rewrite P in X0,X,Y. cbn [andb] in X0.
 assert (U:IqCount.size (cycle s (S j))=0) by exact X.
 assert (V:FrontCount.size (cycle s (S j))=0) by exact Y.
 split;[exact X0|]. split;[exact U|]. split;[exact V|]. intros i I.
 unfold NpcDeepJalIbRank.on. rewrite (NpcDeepJalIqHeld.choice _ (cycle s (S j)) (Z.of_nat i) H ltac:(lia)).
 destruct (MatchHold.ready _) eqn:R.
 - pose proof (proj1 (FrontFlow.transfer e (cycle s (S j)) H)) as E.
   unfold IqCount.take in E. rewrite U,Z.eqb_refl,andb_false_r in E.
   pose proof (proj1 (FrontFlow.split_send e (cycle s (S j)) H)) as F. rewrite <- E,andb_false_r in F.
   destruct (flag _ (NpcDeepJalIqStop.fresh (Z.of_nat i))) eqn:T;[|reflexivity].
   pose proof (NpcDeepJalIqTruncate.enabled _ _ H (Z.of_nat i) ltac:(lia) T) as W.
   exact (False_rect _ (proj2 (FrontCarryValid.accepted _ _ H W F) V)).
 - rewrite (FrontValid.disconnected _ _ _ _ L P). apply Z.bits_0.
Qed.

Lemma arrived init env s t m:DutTrace.legal init env s t -> (0<t)%nat ->
 RobEnqueue.active (fst(s t)) m -> (5<=t)%nat.
Proof.
 intros L T M.
 destruct (StqFastTypeQBOrigin.dispatch _ _ _ _ _ L T M) as (r&O&J&P&_&_&_&V).
 destruct (StqFastTypeQBDSample.held _ _ _ _ m _ L (proj1 M) O) as (b&[B _]&_).
 pose proof (WbRobRetained.prefix _ _ _ _ r L ltac:(lia)) as K.
 assert (R:(0<r)%nat) by (destruct r;[rewrite (MatchPipeEdge.begin_reset _ _ _ _ L) in P;discriminate|lia]).
 pose proof (proj1 M) as I.
 assert (Y:exists a,(0<a<r)%nat /\ IqCount.push (cycle s a)=true).
 { assert (X:PipelineWriteSilence.quiet (cycle s r) \/ exists a,(0<a<r)%nat /\ IqCount.push (cycle s a)=true).
   { clear -K R. induction r as [|r IH];[lia|].
     destruct (Nat.eq_dec r O) as [->|D].
     { left. exact (reset _ _ _ _ K (MatchPipeEdge.begin_reset _ _ _ _ K)). }
     destruct (IH (DutEdge.previous _ _ _ _ K) ltac:(lia)) as [Q|(a&U&A)].
     - destruct (IqCount.push (cycle s r)) eqn:G.
       + right. exists r. split;[lia|exact G].
       + left. exact (PipelineWriteSilence.step _ _ _ _ K Q G).
     - right. exists a. split;[lia|exact A]. }
   destruct X as [[B0 [_ [_ O0]]]|X];[|exact X].
   destruct (Frame.at_edge _ _ _ _ K) as [d H].
   pose proof (room d (cycle s r) H _ I V) as W.
   unfold real in W. rewrite B0,(PipelineWriteEmpty.zero _ O0) in W. destruct (NpcDeepJalIbQueue.bypass _) in W;lia. }
 destruct Y as (a&A&Y). pose proof (WbRobRetained.prefix _ _ _ _ a L ltac:(lia)) as U.
 destruct (Frame.at_edge _ _ _ _ U) as [d H].
 destruct (CacheReply.response d (cycle s a) H Y) as [X Z].
 destruct (NpcDeepJalFaCache.delivered _ _ _ _ U ltac:(lia) X) as (f&W&_&D&_).
 destruct (NpcDeepJalFaOrder.producer _ _ _ _ (WbRobRetained.prefix _ _ _ _ f L ltac:(lia)) ltac:(lia) D) as (c&C&_).
 lia.
Qed.
End PipelineEpochBootQueue.
