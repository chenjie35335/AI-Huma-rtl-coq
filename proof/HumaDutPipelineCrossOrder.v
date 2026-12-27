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
Module PipelineCrossOrder.
Import PipelineCrossPacket.
Import NpcDeepJalIbAgeLive NpcDeepJalIbAgeNext MatchFtqRead PipelineAdjacentRank NpcDeepJalIbAgePop ContGate.

Definition restart env s j t i h r :=
 exists a m b x, MatchRobPath.retired env s t i=Some(a,m) /\
 MatchRobPath.retired env s j O=Some(b,O) /\ (a<x<b)%nat /\ (h<x<r)%nat /\
 clear (cycle s x)=true /\
 StqFastTypeQBBirth.slot (cycle s x)=RobPhysical.index (cycle s t) i /\
 (forall k,(x<k<b)%nat -> running env s k=true /\ pop (cycle s k)=0) /\
 (forall k,(x<k<r)%nat -> NpcDeepJalIbAgePush.push (cycle s k)=0).

Lemma empty init env s x b r:
 DutTrace.legal init env s b -> (x<r<=b)%nat -> clear (cycle s x)=true ->
 (forall k,(x<k<b)%nat -> running env s k=true /\ pop (cycle s k)=0) ->
 0<PipelineAdjacentPosition.total (cycle s b) -> PipelineAdjacentPosition.row s b 0=Some r ->
 forall k,(x<k<r)%nat -> NpcDeepJalIbAgePush.push (cycle s k)=0.
Proof.
 intros L B C Q V O k K.
 pose proof (WbRobRetained.prefix _ _ _ _ (S x) L ltac:(lia)) as P.
 pose proof (proj2 (proj2 (NpcDeepJalIbAgeNext.transition _ _ _ _ P))) as Z.
 rewrite C,andb_false_r in Z.
 pose proof (PipelineAdjacentBetween.at_head _ _ _ (S x) b r L ltac:(lia)
   (fun v D=>proj1 (Q v ltac:(lia))) (fun v D=>proj2 (Q v ltac:(lia))) (or_introl (conj V O))) as R.
 rewrite (proj2 (Q (S x) ltac:(lia))) in R.
 destruct R as [[A M]|[A (_&_&N)]].
 - pose proof (PipelineAdjacentBetween.new _ _ _ _ 0 r P ltac:(lia) ltac:(lia) M). lia.
 - destruct (Nat.eq_dec k (S x)) as [->|D];[|apply N;lia].
   unfold PipelineAdjacentPosition.total in A. lia.
Qed.

Lemma restarted init env s j t i h r a m b x :
 DutTrace.legal init env s j -> MatchRobPath.retired env s t i=Some(a,m) ->
 MatchRobPath.retired env s j O=Some(b,O) -> FrontRetired.route env s j O ->
 source s j O b O r -> (h<=a)%nat -> (r<=b)%nat ->
 0<PipelineAdjacentPosition.total (cycle s b) -> PipelineAdjacentPosition.row s b 0=Some r ->
 (a<x<b)%nat -> clear (cycle s x)=true ->
 StqFastTypeQBBirth.slot (cycle s x)=RobPhysical.index (cycle s t) i ->
 (forall k,(x<k<b)%nat -> running env s k=true /\ pop (cycle s k)=0) ->
 (h<r)%nat /\ restart env s j t i h r.
Proof.
 intros L D E V S1 T B M O X0 C Slot R.
 destruct (PipelineAdjacentSpan.birth _ _ _ _ L _ _ _ V E) as (y&[_ Run]&W).
 pose proof (PipelineAdjacentSequence.origin _ _ _ _ _ _ _ S1 W) as Q. subst y.
 assert (Yr:(x<r)%nat).
 { destruct (Nat.lt_ge_cases x r);[assumption|]. specialize (Run x ltac:(lia)).
   unfold running in Run. rewrite C,andb_false_r in Run. discriminate. }
 pose proof (MatchRobPath.bounds _ _ _ _ _ _ E) as [_ E0].
 split;[lia|]. exists a,m,b,x. refine (conj D (conj E (conj X0 (conj _ (conj C (conj Slot (conj R _)))))));[lia|].
 exact (empty _ _ _ x b r (WbRobRetained.prefix _ _ _ _ b L ltac:(lia)) ltac:(lia) C R M O).
Qed.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j t i h r:nat).
Hypothesis L:DutTrace.legal init env s j.
Hypothesis J:(t<j)%nat.
Hypothesis I:(i<8)%nat.
Hypothesis P:pair_info env s j t i.
Hypothesis H:MatchFtqOrigin.last_write s t (ftq (cycle s t) i) h.
Hypothesis K:MatchFtqOrigin.last_write s j (ftq (cycle s j) O) r.

Theorem classify :
 (h=r /\ same_packet s j t i) \/ PipelineAdjacentBetween.consecutive env s h r \/
 ((h<r)%nat /\ restart env s j t i h r).
Proof.
 pose proof (WbRobRetained.prefix _ _ _ _ t L ltac:(lia)) as Lt.
 destruct P as (a&m&b&n&U&V&D&E&Y&Z&G).
 destruct (PipelineAdjacentSeam.chosen_at _ _ _ _ _ _ _ Lt U D Y) as (u&S0&T&M&X).
 destruct (PipelineAdjacentSeam.chosen_at _ _ _ _ _ _ _ L V E Z) as (v&S1&T1&B&O).
 pose proof (PipelineAdjacentSequence.origin _ _ _ _ _ _ _ S0 H) as O1. subst u.
 pose proof (PipelineAdjacentSequence.origin _ _ _ _ _ _ _ S1 K) as O2. subst v.
 pose proof (MatchRobPath.bounds _ _ _ _ _ _ D) as [_ D1].
 pose proof (MatchRobPath.bounds _ _ _ _ _ _ E) as [_ E0].
 assert (Split:(neighbors s a m b n /\ (forall k,(a<=k<b)%nat -> running env s k=true)) \/
   ((h<r)%nat /\ restart env s j t i h r)).
 { destruct G as [A|(AB&F&[(R&Pop&Idle)|(x&X0&C&Slot&R)])].
   - left. split;[now left|]. destruct A as [-> _]. intros;lia.
   - left. split;[|exact R]. right. split;[exact AB|]. split;[exact F|]. exists a. split;[lia|]. split;[exact Idle|now left].
   - right. subst n. exact (restarted _ _ _ _ _ _ h r _ _ _ _ L D E V S1 (proj2 T) (proj2 T1) B O X0 C Slot R). }
 destruct Split as [[A Run]|R];[|now right;right].
 destruct (Nat.eq_dec h r) as [Eq|NE].
 - subst r. left. split;[reflexivity|].
   exact (interior _ _ _ _ _ _ _ _ _ _ _ L J I S0 S1 H K
     (move _ _ _ _ a m b n L ltac:(lia) A Run)).
 - right;left. apply (PipelineAdjacentBetween.gap init env s a (Z.of_nat m) h r
   (WbRobRetained.prefix _ _ _ _ a L ltac:(lia)) T NE ltac:(lia) X).
   destruct A as [[-> ->]|(AB&->&x&Sx&Gx&Tx)].
   + rewrite Nat2Z.inj_succ in O,B. exact (or_introl (conj B O)).
   + destruct Tx as [[-> Eq]|C].
     * rewrite <-Eq.
       exact (PipelineAdjacentBetween.at_head _ _ _ a b r (WbRobRetained.prefix _ _ _ _ b L ltac:(lia)) ltac:(lia)
         Run Gx (or_introl (conj B O))).
     * specialize (Run x Sx). unfold running in Run. rewrite C,andb_false_r in Run;discriminate.
Qed.

Theorem order : h<>r -> (h<r)%nat.
Proof.
 intros NE. destruct classify as [[E _]|[[D _]|[D _]]];congruence.
Qed.

End Run.
End PipelineCrossOrder.
