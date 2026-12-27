From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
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
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutMatchDecodeBus HumaDutRobFlags.

From Huma Require Import HumaDutStqFastTypeQBNoKill.

From Huma Require Import HumaDutRobDoneEnqueue.

From Huma Require Import HumaDutFrontFlow HumaDutFrontCarryValid HumaDutCacheFlush HumaDutPtabCount
 HumaDutFrontCount HumaDutIqCount HumaDutMatchHold HumaDutMatchFront HumaDutReadTree HumaDutResult
 HumaDutRobFlags HumaDutNpcDeepJalIqStop HumaDutNpcDeepJalIqHeld HumaDutNpcDeepJalIqTruncate
 HumaDutNpcDeepJalIbAgePush HumaDutNpcDeepJalIbRank HumaDutNpcDeepJalIbQueue
 HumaDutNpcDeepJalIbAgeNext HumaDutNpcDeepJalIbAgeDepth HumaDutNpcDeepJalIbAgeTail
 HumaDutStqFastTypeQBPack.
Import MatchFront.

Module PipelineWriteFront.
Lemma inactive d st i: observed d st -> FrontCount.clear st=true -> (i<8)%nat ->
 NpcDeepJalIbRank.on st i=false.
Proof.
 intros H C I.
 assert (G:IqCount.clear st=true).
 { change (PtabCount.clear st=true). rewrite (CacheFlush.clear _ _ H). unfold FrontCount.clear in C. now rewrite C. }
 pose proof (proj1 (FrontFlow.transfer _ _ H)) as E.
 unfold IqCount.take in E. rewrite G,andb_false_r in E.
 pose proof (proj1 (FrontFlow.split_send _ _ H)) as B.
 rewrite <- E,andb_false_r in B.
 destruct (MatchHold.ready st) eqn:R.
 2:{ rewrite (FrontCarryValid.held _ _ H R) in C;discriminate. }
 unfold NpcDeepJalIbRank.on. rewrite (NpcDeepJalIqHeld.choice _ _ (Z.of_nat i) H ltac:(lia)),R.
 destruct (flag st (NpcDeepJalIqStop.fresh (Z.of_nat i))) eqn:T;[|reflexivity].
 pose proof (NpcDeepJalIqTruncate.enabled _ _ H (Z.of_nat i) ltac:(lia) T) as Y.
 rewrite (proj1 (FrontCarryValid.accepted _ _ H Y B)) in C. discriminate.
Qed.
Lemma prior init env s j: DutTrace.legal init env s (S j) ->
 MatchDecodeBus.powered (env j)=true -> FrontCount.clear (cycle s (S j))=false ->
 StqFastTypeQBNoKill.steady (cycle s j).
Proof.
 intros L P C.
 pose proof (CacheFlush.capture _ _ _ _ 260323 865 1264 331213 295 218 (node 158387) (fun st=>flag st 158387)
  L ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
  (fun d st G=>ReadTree.good_bit _ _ _ _ (tap_bit d st G 158387 288 204 ltac:(vm_compute;auto)))) as X.
 unfold FrontCount.clear in C. rewrite C,P in X.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 pose proof (RobFlags.either _ (cycle s j) H (Result.P 158387 288 204) (node 89879) (node 236994) _ _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto)) (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto))) as V.
 change (false=flag (cycle s j) 158387) in X. pose proof (ReadRoute.bit_value _ _ _ _ V) as K. cbn [Result.id] in K. rewrite K in X. symmetry in X. exact (proj1 (orb_false_iff _ _) X).
Qed.
Lemma lane init env s j i : DutTrace.legal init env s (S j) ->
 MatchDecodeBus.powered (env j)=true -> (i<8)%nat -> StqFastTypeQBPack.lane (cycle s (S j)) i=true ->
 StqFastTypeQBNoKill.steady (cycle s j).
Proof.
 intros L P I V. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [e D].
 destruct (NpcDeepJalIbAgeNext.clear (cycle s j)) eqn:F.
 2:{ exact (NpcDeepJalIbAgeTail.normal _ _ D F). }
 pose proof (proj2 (proj2 (NpcDeepJalIbAgeNext.transition _ _ _ _ L))) as S0.
 rewrite P,F in S0. cbn [negb andb] in S0.
 pose proof (NpcDeepJalIbAgeDepth.room _ (cycle s (S j)) H i I V) as W.
 unfold NpcDeepJalIbAgeDepth.real in W. rewrite S0 in W.
 destruct (FrontCount.clear (cycle s (S j))) eqn:C;[|exact (prior _ _ _ _ L P C)].
 destruct (NpcDeepJalIbQueue.bypass _) in W;[|lia].
 unfold NpcDeepJalIbAgePush.push in W. destruct (flag _ _) in W;[|lia].
 destruct (RobEnqueue.onto (NpcDeepJalIbRank.on (cycle s (S j))) 8 0 ltac:(unfold NpcDeepJalIbRank.count in W;lia))
   as (a&A&B&_).
 rewrite (inactive _ (cycle s (S j)) _ H C A) in B. discriminate.
Qed.
End PipelineWriteFront.
