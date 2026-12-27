From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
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

From Huma Require Import HumaDutFrontPacket HumaDutNpcDeepJalIbAgeCapacity HumaDutPipelineAdjacentBetween HumaDutPipelineAdjacentEnd HumaDutPipelineAdjacentFlow.

From Huma Require Import HumaDutPipelineAdjacentSequence HumaDutPipelineAdjacentSpan HumaDutPipelineFrontDirection
 HumaDutFrontRetirePc HumaDutMatchDiagJoint HumaDutNpcDeepJalWriteHistory HumaDutNpcDeepJalRead
 HumaDutStq HumaDutContLast.
From Huma Require Import HumaDutPipelineCrossPacket HumaDutPipelineAdjacentHistory.
From Huma Require Import HumaDutPipelineCrossOrder.
Module PipelineCrossEnds.
Import PipelineCrossOrder PipelineAdjacentHistory.
Import PipelineCrossPacket.
Import NpcDeepJalIbAgeLive NpcDeepJalIbAgeNext MatchFtqRead PipelineAdjacentRank NpcDeepJalIbAgePop ContGate.

Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j t i h r:nat).
Hypothesis L:DutTrace.legal init env s j.
Hypothesis J:(t<j)%nat.
Hypothesis P:pair_info env s j t i.
Hypothesis H:MatchFtqOrigin.last_write s t (ftq (cycle s t) i) h.
Hypothesis K:MatchFtqOrigin.last_write s j (ftq (cycle s j) O) r.


Hypothesis NE:h<>r.
Theorem first : lane (cycle s j) O=0.
Proof.
 pose proof (WbRobRetained.prefix _ _ _ _ t L ltac:(lia)) as Lt.
 destruct (weak _ _ _ _ _ P) as (a&m&b&n&U&V&D&E&Y&Z&G).
 destruct (PipelineAdjacentSeam.chosen_at _ _ _ _ _ _ _ Lt U D Y) as (u&S0&T&M&X).
 destruct (PipelineAdjacentSeam.chosen_at _ _ _ _ _ _ _ L V E Z) as (v&S1&T1&B&Row).
 pose proof (PipelineAdjacentSequence.origin _ _ _ _ _ _ _ S0 H) as O1. subst u.
 pose proof (PipelineAdjacentSequence.origin _ _ _ _ _ _ _ S1 K) as O2. subst v.
 destruct (PipelineAdjacentPredecessor.earlier _ _ _ _ _ _ _ _ L S1) as (_&Q&Limit&_).
 destruct S1 as (_&_&_&_&Bound&_).
 set (l:=lane (cycle s j) O) in *.
 destruct (Z.eq_dec l 0);[assumption|]. exfalso.
 pose proof (MatchRobPath.bounds _ _ _ _ _ _ E) as [_ W].
 assert (A:there s b (Z.of_nat n) r l).
 { split;[exact T1|]. split;[lia|]. split;[lia|]. split;[exact Row|exact Q]. }
 assert (C:there s a (Z.of_nat m+1) r l).
 { destruct G as [[-> ->]|(D0&->&x&Dx&Gx&Tx)].
   - replace (Z.of_nat m+1) with (Z.of_nat (S m)) by lia. exact A.
   - destruct (PipelineAdjacentSeam.idle _ _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ b L ltac:(lia)) (proj2 Dx) Gx A) as [Clear Old].
     destruct Tx as [[-> Eq]|Bad];[now rewrite Eq in Old|congruence]. }
 pose proof (MatchRobPath.bounds _ _ _ _ _ _ D) as [_ W0].
 pose proof (PipelineAdjacentHistory.previous init env s a _ _ _ (WbRobRetained.prefix _ _ _ _ a L ltac:(lia)) C ltac:(lia)) as Prior.
 replace (Z.of_nat m+1-1) with (Z.of_nat m) in Prior by lia. rewrite X in Prior. congruence.
Qed.

Theorem terminal :
 lane (cycle s t) i=7 \/ on (cycle s h) (S (Z.to_nat (lane (cycle s t) i)))=false \/ restart env s j t i h r.
Proof.
 pose proof (WbRobRetained.prefix _ _ _ _ t L ltac:(lia)) as Lt.
 destruct P as (a&m&b&n&U&V&D&E&Y&Z&G).
 destruct (PipelineAdjacentSeam.chosen_at _ _ _ _ _ _ _ Lt U D Y) as (u&S0&T&M&X).
 destruct (PipelineAdjacentSeam.chosen_at _ _ _ _ _ _ _ L V E Z) as (v&S1&T1&B&Row).
 pose proof (PipelineAdjacentSequence.origin _ _ _ _ _ _ _ S0 H) as O1. subst u.
 pose proof (PipelineAdjacentSequence.origin _ _ _ _ _ _ _ S1 K) as O2. subst v.
 destruct (PipelineAdjacentPredecessor.earlier _ _ _ _ _ _ _ _ Lt S0) as ((k&w&p&Path)&Q&Lower&_).
 destruct S0 as (_&_&_&_&Bound&Valid&_).
 set (l:=lane (cycle s t) i) in *.
 destruct (Z.eq_dec l 7);[now left|]. right.
 destruct (on (cycle s h) (S (Z.to_nat l))) eqn:Y1;[|now left]. right.
 assert (Full:l+1<NpcDeepJalIbAgePush.push (cycle s h)).
 { unfold NpcDeepJalIbAgePush.push in *. destruct (flag (cycle s h) 108053);[|lia].
   pose proof (strict _ (Z.to_nat l) (S (Z.to_nat l)) ltac:(lia) Valid).
   pose proof (strict _ (S (Z.to_nat l)) 8%nat ltac:(lia) Y1).
   pose proof (PipelineAdjacentCursor.packed _ _ _ _ _ _ _ _ _ (Z.to_nat l) Lt Path ltac:(lia) Valid). lia. }
 pose proof (MatchRobPath.bounds _ _ _ _ _ _ D) as [_ D0].
 pose proof (MatchRobPath.bounds _ _ _ _ _ _ E) as [_ E0].
 destruct (PipelineAdjacentNeighbor.following _ _ _ a (Z.of_nat m) h l
   (WbRobRetained.prefix _ _ _ _ a L ltac:(lia)) T ltac:(lia) ltac:(lia) Full X Q) as [Size After].
 destruct G as [[-> ->]|(AB&->&[(Run&Eq&Gx)|(x&X0&C&Slot&R)])].
 - rewrite Nat2Z.inj_succ in Row. unfold Z.succ in Row. congruence.
 - rewrite <-Eq in Size,After.
   pose proof (proj2 (PipelineAdjacentNeighbor.continuous _ _ _ a b h
      (WbRobRetained.prefix _ _ _ _ b L ltac:(lia)) ltac:(lia) Run Gx Size After)) as Same.
   change (PipelineAdjacentPosition.row s b 0=Some r) in Row. congruence.
 - exact (proj2 (restarted _ _ _ _ _ _ h r _ _ _ _ L D E V S1 (proj2 T) (proj2 T1) B Row X0 C Slot R)).
Qed.
End Run.
End PipelineCrossEnds.
