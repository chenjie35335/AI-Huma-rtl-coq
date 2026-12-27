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

From Huma Require Import HumaDutRobDoneEnqueue.

From Huma Require Import HumaDutFrontFlow HumaDutFrontCarryValid HumaDutCacheFlush HumaDutPtabCount
 HumaDutFrontCount HumaDutIqCount HumaDutMatchHold HumaDutMatchFront HumaDutNpcDeepJalIqStop
 HumaDutNpcDeepJalIqHeld HumaDutNpcDeepJalIqTruncate HumaDutNpcDeepJalIbAgePush
 HumaDutNpcDeepJalIbRank HumaDutNpcDeepJalIbQueue HumaDutNpcDeepJalIbAgeNext
 HumaDutNpcDeepJalIbAgeDepth HumaDutNpcDeepJalIbAgeTail HumaDutStqFastTypeQBPack.
Import MatchFront.

From Huma Require Import HumaDutPipelineWriteFront HumaDutCacheReply HumaDutFrontCountEdge
 HumaDutIqCountEdge HumaDutFrontValid HumaDutNpcDeepJalIbAgePop.
Import PipelineWriteFront.

Module PipelineWriteEmpty.
Lemma clean d st: observed d st -> FrontCount.clear st=true ->
 IqCount.count st=0 /\ FrontCount.count st=0.
Proof.
 intros H C.
 assert (G:IqCount.clear st=true).
 { change (PtabCount.clear st=true). rewrite (CacheFlush.clear _ _ H). unfold FrontCount.clear in C. now rewrite C. }
 pose proof (proj1 (FrontFlow.transfer _ _ H)) as E.
 unfold IqCount.take in E. rewrite G,andb_false_r in E.
 pose proof (proj2 (FrontFlow.split_send _ _ H)) as B.
 rewrite <- E in B.
 assert (Z:IqCount.push st=false).
 { destruct (IqCount.push st) eqn:F;[|reflexivity].
   change (PtabCount.clear st=true) in G.
   rewrite (proj2 (CacheReply.response _ _ H F)) in G. discriminate. }
 split.
 - unfold IqCount.count,IqCount.take. rewrite G,Z,andb_false_r. reflexivity.
 - unfold FrontCount.count,FrontCount.take. rewrite C,B,andb_false_r. reflexivity.
Qed.
Lemma stale init env s j i:DutTrace.legal init env s (S j) -> FrontCount.clear (cycle s j)=true -> (i<8)%nat ->
 NpcDeepJalIbRank.on (cycle s (S j)) i=false.
Proof.
 intros L C I. destruct (Frame.at_edge _ _ _ _ L) as [e H].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d D].
 destruct (clean d (cycle s j) D C) as [A B].
 pose proof (proj1 (IqCountEdge.transition _ _ _ _ L)) as X.
 pose proof (proj1 (FrontCountEdge.transition _ _ _ _ L)) as Y.
 unfold cycle in A,B. rewrite A in X. rewrite B in Y.
 assert (U:IqCount.size (cycle s (S j))=0) by (unfold cycle;rewrite X;destruct (MatchDecodeBus.powered _);reflexivity).
 assert (V:FrontCount.size (cycle s (S j))=0) by (unfold cycle;rewrite Y;destruct (MatchDecodeBus.powered _);reflexivity).
 unfold NpcDeepJalIbRank.on. rewrite (NpcDeepJalIqHeld.choice _ (cycle s (S j)) (Z.of_nat i) H ltac:(lia)).
 destruct (MatchHold.ready _) eqn:R.
 - pose proof (proj1 (FrontFlow.transfer e (cycle s (S j)) H)) as E.
   unfold IqCount.take in E. rewrite U,Z.eqb_refl,andb_false_r in E.
   pose proof (proj1 (FrontFlow.split_send e (cycle s (S j)) H)) as F. rewrite <- E,andb_false_r in F.
   destruct (flag _ (NpcDeepJalIqStop.fresh (Z.of_nat i))) eqn:T;[|reflexivity].
   pose proof (NpcDeepJalIqTruncate.enabled _ _ H (Z.of_nat i) ltac:(lia) T) as W.
   exact (False_rect _ (proj2 (FrontCarryValid.accepted _ _ H W F) V)).
 - destruct (flag (env j) 2) eqn:P.
   + rewrite (NpcDeepJalIqHeld.stored _ _ _ _ (Z.of_nat i) L ltac:(lia) P). exact (inactive _ _ _ D C I).
   + rewrite (FrontValid.disconnected _ _ _ _ L P). apply Z.bits_0.
Qed.
Import NpcDeepJalIbAgeDepth NpcDeepJalIbAgePush NpcDeepJalIbAgeNext.
Lemma zero st:(forall i,(i<8)%nat -> NpcDeepJalIbRank.on st i=false) -> push st=0.
Proof.
 intro D. pose proof (NpcDeepJalIbAgePush.range st) as P.
 unfold push in *. destruct (flag st 108053);[|reflexivity].
 destruct (Z.eq_dec (NpcDeepJalIbRank.count st 8) 0) as [A|A];[exact A|].
 destruct (RobEnqueue.onto (NpcDeepJalIbRank.on st) 8 0 ltac:(unfold NpcDeepJalIbRank.count in *;lia))
   as (i&I&X&_). rewrite (D i I) in X. discriminate.
Qed.
Lemma absent init env s j i:DutTrace.legal init env s (S(S j)) ->
 MatchDecodeBus.powered (env j)=true -> (i<8)%nat -> StqFastTypeQBPack.lane (cycle s (S(S j))) i=true ->
 StqFastTypeQBNoKill.steady (cycle s j).
Proof.
 intros L P I V. pose proof (DutEdge.previous _ _ _ _ L) as K.
 destruct (Frame.at_edge _ _ _ _ L) as [e H]. destruct (Frame.at_edge _ _ _ _ K) as [d D].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ K)) as [f F].
 destruct (FrontCount.clear (cycle s (S j))) eqn:C;[|exact (prior _ _ _ _ K P C)].
 destruct (clear (cycle s j)) eqn:G;[|exact (NpcDeepJalIbAgeTail.normal _ _ F G)].
 pose proof (proj2 (proj2 (transition _ _ _ _ K))) as X. rewrite G,P in X. cbn [negb andb] in X.
 pose proof (zero _ (fun a=>inactive _ (cycle s (S j)) a D C)) as B.
 pose proof (NpcDeepJalIbAgePop.fits d (cycle s (S j)) D) as W.
 rewrite X,B in W.
 pose proof (proj2 (proj2 (transition _ _ _ _ L))) as Y.
 unfold depth in Y. rewrite X,B,(Z.le_antisymm _ _ (proj2 W) (proj1 W)) in Y.
 pose proof (room e (cycle s (S(S j))) H i I V) as R.
 unfold real in R. rewrite Y,(zero _ (fun a=>stale _ _ _ _ a L C)) in R.
 destruct (NpcDeepJalIbQueue.bypass _), (MatchDecodeBus.powered _ && _); cbn in R;lia.
Qed.
End PipelineWriteEmpty.
