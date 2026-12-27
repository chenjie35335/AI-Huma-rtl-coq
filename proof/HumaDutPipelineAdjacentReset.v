From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutPc.
Import Bus.

From Huma Require Import HumaDutMatchFtqLogic.

Import MatchFtqBus.

From Huma Require Import HumaDutLoadCore HumaDutStqWrite.
Import LoadLogic.
From Huma Require Import HumaDutExMulMask.

From Huma Require Import HumaDutMatchFront HumaDutWbRobRetained HumaDutRobDoneEnqueue.
Import MatchFront.

From Huma Require Import HumaDutMatchPipeEdge.
Import ExMulMask.
From Huma Require Import HumaDutNpcDeepJalIbEntry.
Import NpcDeepJalIbEntry.
From Huma Require Import HumaDutNpcDeepJalIbMux.
Import NpcDeepJalIbMux.
From Huma Require Import HumaDutNpcDeepJalIbTable HumaDutNpcDeepJalIbSelected.
Import NpcDeepJalIbTable NpcDeepJalIbSelected.

From Huma Require Import HumaDutNpcDeepJalIbQueue.
Import NpcDeepJalIbQueue MatchPipeEdge.

From Huma Require Import HumaDutNpcDeepJalIbRank.
Import NpcDeepJalIbRank.
From Huma Require Import HumaDutNpcDeepJalIbCompare.
Import NpcDeepJalIbCompare.
From Huma Require Import HumaDutPipelineLastRob HumaDutPipelineLastIb HumaDutPipelineLastRank
 HumaDutNpcDeepJalIbUnique HumaDutNpcDeepJalIbAgePush HumaDutNpcDeepJalIbEntry HumaDutPipelineTimes HumaDutNpcDeepLifeWindow HumaDutNpcDeepJalIbAgePrefix HumaDutRobDoneEnqueue HumaDutWbRobRetained.
From Huma Require Import HumaDutMatchFtqOrigin HumaDutFrontRetired HumaDutPipelineValid HumaDutMatchDecodeBus
 HumaDutMatchRobPath HumaDutMatchFtqRead HumaDutMatchFtqEdge HumaDutNpcDeepJalIbOrigin
 HumaDutNpcDeepJalIbAgeLive HumaDutNpcDeepJalIbAgeOrigin HumaDutNpcDeepJalIbAgeNext
 HumaDutNpcDeepJalIbAgeDepth HumaDutRobDoneTally.
From Huma Require Import HumaDutPipelineAdjacentLane HumaDutPipelineAdjacentRank HumaDutPipelineAdjacentOrigin
 HumaDutPipelineAdjacentRob HumaDutPipelineRetired HumaDutStqFastTypeQBSpan HumaDutStqFastTypeQBOrder
 HumaDutStqFastTypeQBDispatchOrder HumaDutStqFastTypeQBNoKill HumaDutStqFastTypeQNoA
 HumaDutNpcDeepJalIbAgePop HumaDutNpcDeepJalIbAgeTail HumaDutContNextGate.
From Huma Require Import HumaDutPipelineAdjacentRepair HumaDutStqFastTypeQBTime HumaDutStqFastTypeQBPack.

From Huma Require Import HumaDutPipelineAdjacentCursor HumaDutPipelineAdjacentNeighbor HumaDutPipelineAdjacentSeam HumaDutPipelineAdjacentPosition
 HumaDutPipelineAdjacentPredecessor HumaDutPipelineAdjacentBoundary HumaDutStqFastTypeQBBirth
 HumaDutRobDonePhysical HumaDutWbRobGeneration HumaDutCsrIrq HumaDutReadRoute.
From Huma Require Import HumaDutPipelineAdjacentSpan HumaDutPipelineAdjacentFlow HumaDutPipelineAdjacentHit
 HumaDutPipelineAdjacentMiss HumaDutPipelineAdjacentCorrection HumaDutPipelineAdjacentCleared
 HumaDutPipelineAdjacentPredict HumaDutNpcDeepRecord HumaDutNpcNextOrigin HumaDutNpc
 HumaDutFrontPacket HumaDutNpcDeepJalIbAgeGate HumaDutNpcDeepJalIbAgeCapacity
 HumaDutNpcDeepJalIbAgeLaunch HumaDutNpcDeepJalIbEdge HumaDutEdge.
From Huma Require Import HumaDutPipelineAdjacentRestart HumaDutCacheFlush HumaDutReadTree
 HumaDutPtabCount HumaDutFrontCount HumaDutIqCount HumaDutFrontFlow HumaDutWbRobEnqueue
 HumaDutNpcDeepJalIbAgeGeneration HumaDutRobFlags HumaDutResult.
Module PipelineAdjacentReset.
Import WbRobRetained MatchDecodeBus ContGate PipelineAdjacentFlow.
Lemma recovery init env s j: DutTrace.legal init env s (S j) ->
 powered (env j)=true -> FrontCount.clear (cycle s (S j))=NpcDeepJalIbAgeNext.clear (cycle s j).
Proof.
 intros L P.
 pose proof (CacheFlush.capture _ _ _ _ 260323 865 1264 331213 295 218 (node 158387) (fun st=>flag st 158387)
  L ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
  (fun d st G=>ReadTree.good_bit _ _ _ _ (tap_bit d st G 158387 288 204 ltac:(vm_compute;auto)))) as X.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 pose proof (RobFlags.either _ (cycle s j) H (Result.P 158387 288 204) (node 89879) (node 236994) _ _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto)) (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto))) as V.
 pose proof (ReadRoute.bit_value _ _ _ _ V) as K. cbn [Result.id] in K.
 pose proof (CsrIrq.lor _ _ H 108109 288 75 89879 236994 _ _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto)) (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto))) as Z.
 unfold FrontCount.clear,NpcDeepJalIbAgeNext.clear. rewrite X,P,K. symmetry;exact (ReadRoute.bit_value _ _ _ _ Z).
Qed.
Lemma quiet init env s j: DutTrace.legal init env s (S j) ->
 IqCount.take (cycle s j)=false -> PtabCount.clear (cycle s (S j))=FrontCount.clear (cycle s (S j)).
Proof.
 intros L N. destruct (Frame.at_edge _ _ _ _ L) as [d H]. rewrite (CacheFlush.clear _ (cycle s (S j)) H).
 pose proof (CacheFlush.capture _ _ _ _ 260571 866 8 331044 365 315 (node 158767) (fun st=>flag st 158767)
  L ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
  (fun d st G=>ReadTree.good_bit _ _ _ _ (tap_bit d st G 158767 361 13 ltac:(vm_compute;auto)))) as X.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [e B].
 pose proof (CsrIrq.land e (cycle s j) B 158767 361 13 158759 173009 _ _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ B 158759 119 269 ltac:(vm_compute;auto)) (tap_bit _ _ B 173009 360 177 ltac:(vm_compute;auto))) as V.
 pose proof (ReadRoute.bit_value _ _ _ _ V) as F. change (flag (cycle s j) 158767=flag (cycle s j) 158759 && flag (cycle s j) 173009) in F. rewrite X,F,<-(proj1 (FrontFlow.transfer _ (cycle s j) B)),N,andb_false_l,andb_false_r,orb_false_r. reflexivity.
Qed.
Lemma power init env s j i x:
 DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j -> (i<7)%nat ->
 let st:=cycle s j in rst st=true -> active st (S i)=true -> redirect s j i=Some x ->
 (x<j)%nat -> powered (env x)=true.
Proof.
 intros L N I st R A U J0.
 unfold redirect in U. cbv zeta in U. change (fst(s j)) with st in U.
 destruct (Npc.ctl st i) eqn:C;[|discriminate].
 destruct (NpcNextOrigin.origin _ _ _) as [[[|q] l]|] eqn:O;try discriminate.
 destruct (PipelineAdjacentPredict.miss _ _) eqn:M;[|discriminate].
 injection U as <-.
 change (NpcDeepRecord.source s j st i (S q) l) in O.
 destruct (PipelineAdjacentRob.pair _ _ _ _ i L N ltac:(lia) R A) as (t&m&u&n&P&Q&Ord).
 pose proof (proj1 (proj1 P)) as T.
 destruct (NpcNextOrigin.source _ _ _ _ _ O) as (J&W&Hit&_).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [d0 H0].
 pose proof (proj1 (WbRobEnqueue.selected _ _ _ _ H0
   (proj1 (proj2 (WbRobGeneration.held _ _ _ _ _ _ P))) (proj2 P))) as Z.
 assert (K:(S t<S q)%nat).
 { destruct (Nat.lt_ge_cases (S t) (S q));[assumption|].
   specialize (W (S t) ltac:(lia)). unfold st,cycle in W. congruence. }
 exact (proj1 (NpcDeepJalIbAgeGeneration.running _ _ _ _ _ (proj1 P) (S(S q)) ltac:(lia))).
Qed.
End PipelineAdjacentReset.
