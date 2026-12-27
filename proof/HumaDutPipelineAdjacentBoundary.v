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
Module PipelineAdjacentBoundary.
Import NpcDeepJalIbAgeLive NpcDeepJalIbAgeNext MatchFtqRead PipelineAdjacentRank NpcDeepJalIbAgePop.
Theorem pair init env s j i:DutTrace.legal init env s j ->
 StqFastTypeQNoA.rv32im s j -> (i<7)%nat -> ContGate.rst (cycle s j)=true ->
 ContGate.active (cycle s j) (S i)=true -> 
 exists a m b n,FrontRetired.route env s j i /\ FrontRetired.route env s j (S i) /\
 MatchRobPath.retired env s j i=Some(a,m) /\ MatchRobPath.retired env s j (S i)=Some(b,n) /\
 StqFastTypeQBPack.lane (cycle s a) m=true /\ StqFastTypeQBPack.lane (cycle s b) n=true /\
 ((a=b /\ n=S m) \/ ((a<b)%nat /\ n=O /\ exists x,(a<=x<b)%nat /\
 (forall k,(x<k<b)%nat -> pop (cycle s k)=0) /\
 ((x=a /\ pop (cycle s x)=Z.of_nat m+1) \/ clear (cycle s x)=true))).
Proof.
 intros L N I R A.
 destruct (PipelineAdjacentRob.pair _ _ _ _ i L N ltac:(lia) R A) as (t&m&u&n&P&Q&O).
 destruct (PipelineAdjacentOrigin.from_slot _ _ _ _ L N i _ _ ltac:(lia) P) as [V (a&X&D)].
 destruct (PipelineAdjacentOrigin.from_slot _ _ _ _ L N (S i) _ _ ltac:(lia) Q) as [W (b&Y&E)].
 exists a,m,b,n. refine (conj V (conj W (conj D (conj E _)))).
 pose proof (proj1 (proj1 P)) as T. pose proof (proj1 (proj1 Q)) as U.
 pose proof (proj1 (StqFastTypeQBDispatchOrder.ordered _ _ _ _ (S t) m (S u) n _ _ L
   ltac:(lia) ltac:(lia) (proj1 (proj2 P)) (proj1 (proj2 Q)) X Y)
   ltac:(unfold StqFastTypeQBOrder.younger,PipelineAdjacentRob.relation in *;lia)) as Z.
 unfold StqFastTypeQBOrder.younger in Z.
 split;[|split].
 - exact (proj2 (proj2 (proj2 (PipelineAdjacentLane.source _ _ _ _ _ _
     (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) (proj1 (proj2 P)) X)))).
 - exact (proj2 (proj2 (proj2 (PipelineAdjacentLane.source _ _ _ _ _ _
     (WbRobRetained.prefix _ _ _ _ (S u) L ltac:(lia)) (proj1 (proj2 Q)) Y)))).
 - destruct (Nat.eq_dec a b) as [J|J].
   + subst b. left. exact (conj eq_refl (PipelineAdjacentLane.same _ _ _ _ _ _ _ _ _ _ _ L P Q O X Y)).
   + right. split;[lia|].
     destruct (PipelineAdjacentRepair.split_path _ _ _ _ _ _ _ _ _ _ _ _ L P Q O X Y) as [S0|(x&K&C&_&Y0&M)].
     * destruct (PipelineAdjacentLane.cross _ _ _ _ _ _ _ _ _ _ _ _ L P Q O X Y ltac:(lia) S0) as (C&G&M).
       split;[exact M|]. exists a. split;[lia|]. exact (conj G (or_introl (conj eq_refl C))).
     * pose proof (StqFastTypeQBTime.rename_bound _ _ _ _ X). split;[exact M|].
       exists x. split;[lia|]. split;[intros k K0;exact (proj2 (Y0 k K0))|now right].
Qed.
End PipelineAdjacentBoundary.
