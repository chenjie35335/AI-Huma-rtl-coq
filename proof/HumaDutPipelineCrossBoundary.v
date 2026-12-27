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

From Huma Require Import HumaDutRobDonePhysical HumaDutStqFastTypeQBBirth HumaDutWbRobGeneration
 HumaDutPipelineCrossPacket HumaDutPipelineCrossLane HumaDutPipelineCrossCut HumaDutPipelineCrossRepair
 HumaDutNpcDeepJalIbAgeLaunch HumaDutContLast.
Module PipelineCrossBoundary.
Import NpcDeepJalIbAgeLive NpcDeepJalIbAgeNext MatchFtqRead PipelineAdjacentRank NpcDeepJalIbAgePop.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j t i:nat).
Hypothesis L:DutTrace.legal init env s j.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis R:ContGate.rst (cycle s j)=true.
Hypothesis A:ContGate.active (cycle s j) O=true.
Hypothesis Last:ContLast.latest s j t i.
Hypothesis Z:word (cycle s t) 89879=0.
Definition event x:=exists a0 m0,
 WbRobGeneration.origin env s t (RobPhysical.index (cycle s t) i) a0 m0 /\ (S a0<x<t)%nat.
Lemma details :

 exists a m b n,FrontRetired.route env s t i /\ FrontRetired.route env s j O /\
 MatchRobPath.retired env s t i=Some(a,m) /\ MatchRobPath.retired env s j O=Some(b,n) /\
 StqFastTypeQBPack.lane (cycle s a) m=true /\ StqFastTypeQBPack.lane (cycle s b) n=true /\
 ((a=b /\ n=S m) \/ ((a<b)%nat /\ n=O /\
 (((forall k,(a<=k<b)%nat -> running env s k=true) /\ pop (cycle s a)=Z.of_nat m+1 /\
 (forall k,(a<k<b)%nat -> pop (cycle s k)=0)) \/
 exists x,(a<x<b)%nat /\ event x /\ clear (cycle s x)=true /\
 StqFastTypeQBBirth.slot (cycle s x)=RobPhysical.index (cycle s t) i /\
 forall k,(x<k<b)%nat -> running env s k=true /\ pop (cycle s k)=0))).

Proof.
 pose proof (proj1 Last) as J.
 pose proof (WbRobRetained.prefix _ _ _ _ t L ltac:(lia)) as Lt.
 destruct (PipelineCrossCut.pair init env s j t i L N R A Last Z) as (u&m&v&n&P&Q&Rel).
 destruct (PipelineAdjacentOrigin.from_slot _ _ _ _ Lt ltac:(intros x k B;apply N;lia) i _ _
   (proj1 (proj1 (proj2 (proj2 Last)))) P) as [V (a&X&D)].
 destruct (PipelineAdjacentOrigin.from_slot _ _ _ _ L N O _ _ ltac:(lia) Q) as [W (b&Y&E)].
 exists a,m,b,n. refine (conj V (conj W (conj D (conj E _)))).
 pose proof (proj1 (proj1 P)) as T. pose proof (proj1 (proj1 Q)) as U.
 pose proof (proj1 (StqFastTypeQBDispatchOrder.ordered _ _ _ _ (S u) m (S v) n _ _ L
   ltac:(lia) ltac:(lia) (proj1 (proj2 P)) (proj1 (proj2 Q)) X Y)
   (PipelineCrossLane.ordered _ _ _ _ _ _ _ _ Rel)) as Y0.
 unfold StqFastTypeQBOrder.younger in Y0.
 split;[|split].
 - exact (proj2 (proj2 (proj2 (PipelineAdjacentLane.source _ _ _ _ _ _
     (WbRobRetained.prefix _ _ _ _ (S u) L ltac:(lia)) (proj1 (proj2 P)) X)))).
 - exact (proj2 (proj2 (proj2 (PipelineAdjacentLane.source _ _ _ _ _ _
     (WbRobRetained.prefix _ _ _ _ (S v) L ltac:(lia)) (proj1 (proj2 Q)) Y)))).
 - destruct (Nat.eq_dec a b) as [J0|J0].
   + subst b. left. exact (conj eq_refl (PipelineCrossLane.same init env s j t _ _ _ _ _ _ _ L ltac:(lia) P Q Rel X Y)).
   + right. split;[lia|].
     destruct (PipelineCrossRepair.split_path init env s j t _ _ _ _ _ _ _ _ L ltac:(lia) P Q Rel X Y) as [S0|(x&K&X0&C&Slot&Y1&M)].
     * destruct (PipelineCrossLane.cross init env s j t _ _ _ _ _ _ _ _ L ltac:(lia) P Q Rel X Y ltac:(lia) S0) as (C&G&M).
       split;[exact M|]. left. split;[|exact (conj C G)].
       pose proof (StqFastTypeQBTime.rename_bound _ _ _ _ Y) as U0.
       intros k K. destruct (S0 k ltac:(lia)) as [G0 S1].
       destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ k L ltac:(lia))) as [d H].
       unfold running,cycle. now rewrite G0,(NpcDeepJalIbAgeLaunch.normal _ _ H S1).
     * pose proof (StqFastTypeQBTime.rename_bound _ _ _ _ X). split;[exact M|].
       right. exists x. split;[lia|]. split;[exists u,m;split;[exact P|lia]|exact (conj C (conj Slot Y1))].
Qed.
Theorem pair : PipelineCrossPacket.pair_info env s j t i.
Proof.
 destruct details as (a&m&b&n&U&V&D&E&Y&Q&G).
 exists a,m,b,n. refine (conj U (conj V (conj D (conj E (conj Y (conj Q _)))))).
 destruct G as [J|[J [P [F|(x&X&_&C)]]]];[now left|now right;auto|].
 right. split;[exact J|]. split;[exact P|]. right. exists x. auto.
Qed.
Theorem repaired a m b x:
 MatchRobPath.retired env s t i=Some(a,m) -> MatchRobPath.retired env s j O=Some(b,O) ->
 (a<x<b)%nat -> clear (cycle s x)=true ->
 (forall k,(x<k<b)%nat -> running env s k=true) -> event x.
Proof.
 intros D E B C F.
 destruct details as (u&v&y&w&_&_&D'&E'&_&_&G).
 rewrite D in D'. rewrite E in E'. injection D' as <- <-. injection E' as <- <-.
 destruct G as [[H _]|[_ [_ [[R0 _]|(z&K&T&C0&_&P)]]]];[lia| |].
 - specialize (R0 x ltac:(lia)). unfold running in R0. rewrite C,andb_false_r in R0;discriminate.
 - destruct (Nat.lt_trichotomy x z) as [J|[->|J]];[|exact T|].
   + specialize (F z ltac:(lia)). unfold running in F. rewrite C0,andb_false_r in F;discriminate.
   + pose proof (proj1 (P x ltac:(lia))) as H. unfold running in H. rewrite C,andb_false_r in H;discriminate.
Qed.
End Trace.
End PipelineCrossBoundary.
