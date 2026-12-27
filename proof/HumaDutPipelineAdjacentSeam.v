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
From Huma Require Import HumaDutPipelineAdjacentRank HumaDutPipelineAdjacentCursor HumaDutPipelineFrontContiguous
 HumaDutFrontPacket HumaDutNpcDeepJalIbAgeTail HumaDutNpcDeepJalIbAgeCapacity HumaDutNpcDeepJalIbEdge.

From Huma Require Import HumaDutNpcDeepJalIbAgePop HumaDutNpcDeepJalIbAgeReduce HumaDutNpcDeepJalIbAgeMatch
 HumaDutNpcDeepJalIbLayout HumaDutNpcDeepJalIbAgeGate HumaDutEdge HumaDutMatchDecodeBus HumaDutStqFastTypeQBPack.

From Huma Require Import HumaDutPipelineAdjacentPosition HumaDutPipelineAdjacentHistory HumaDutPipelineAdjacentPredecessor
 HumaDutStqFastTypeQNoA HumaDutContNextGate HumaDutPipelineAdjacentBoundary.
Module PipelineAdjacentSeam.
Import NpcDeepJalIbAgeLive NpcDeepJalIbAgeNext NpcDeepJalIbAgeDepth NpcDeepJalIbAgePop
 PipelineAdjacentPosition PipelineAdjacentHistory PipelineAdjacentRank MatchFtqRead.
Lemma chosen_at init env s j i a m :
 DutTrace.legal init env s j -> FrontRetired.route env s j i ->
 MatchRobPath.retired env s j i=Some (a,m) -> StqFastTypeQBPack.lane (cycle s a) m=true ->
 exists h,source s j i a m h /\ (0<h<=a)%nat /\ Z.of_nat m<total (cycle s a) /\ row s a (Z.of_nat m)=Some h.
Proof.
 intros L R A V.
 destruct (get _ _ _ _ _ _ _ L R A) as [h S0].
 destruct R as (b&n&r&q&D&(N&Y&Z)&O&P&T).
 rewrite A in D. injection D as <- <-.
 destruct (MatchRobPath.bounds _ _ _ _ _ _ A) as [M B].
 pose proof (WbRobRetained.prefix _ _ _ _ a L ltac:(lia)) as K.
 destruct (FrontRetired.select _ _ _ _ _ _ _ K M O N) as (l&H&G&U&W&C).
 rewrite C in Y. change (word (cycle s r) 255825=ftq (cycle s j) i) in Y.
 exists h. split;[exact S0|].
 destruct S0 as (I&X&F&E&_).
 assert (h=r).
 { destruct (Nat.lt_trichotomy h r) as [J|[J|J]];auto.
   - specialize (E r ltac:(lia)). rewrite X,<-Y in E. congruence.
   - specialize (T h ltac:(lia)). rewrite Y,<-X in T. congruence. }
 subst h. split;[lia|]. exact (PipelineAdjacentPosition.read _ _ _ _ _ _ _ K ltac:(lia) M V O).
Qed.
Lemma idle init env s x b h l:
 DutTrace.legal init env s b -> (x<b)%nat -> (forall k,(x<k<b)%nat -> pop (cycle s k)=0) ->
 there s b 0 h l -> clear (cycle s x)=false /\ there s x (pop (cycle s x)) h l.
Proof.
 induction b as [|b IH];intros L B N V;[lia|].
 destruct (Nat.eq_dec x b) as [->|D];[exact (zero _ _ _ _ _ _ L V)|].
 pose proof (proj2 (zero _ _ _ _ _ _ L V)) as W.
 rewrite (N b ltac:(lia)) in W.
 exact (IH (DutEdge.previous _ _ _ _ L) ltac:(lia) ltac:(intros;apply N;lia) W).
Qed.
Theorem first init env s j i:
 DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j -> (i<7)%nat ->
 ContGate.rst (cycle s j)=true -> ContGate.active (cycle s j) (S i)=true ->
 ftq (cycle s j) i<>ftq (cycle s j) (S i) -> lane (cycle s j) (S i)=0.
Proof.
 intros L N I R A F.
 destruct (PipelineAdjacentBoundary.pair _ _ _ _ _ L N I R A) as (a&m&b&n&U&V&D&E&Y&Z&G).
 destruct (chosen_at _ _ _ _ _ _ _ L U D Y) as (h&S0&H&M&X).
 destruct (chosen_at _ _ _ _ _ _ _ L V E Z) as (r&S1&T&P&O).
 destruct (PipelineAdjacentPredecessor.earlier _ _ _ _ _ _ _ _ L S1) as (_&Q&J&_).
 destruct S0 as (_&First&_). destruct S1 as (_&Second&_&_&B&_).
 set (l:=lane (cycle s j) (S i)) in *.
 destruct (Z.eq_dec l 0);[assumption|]. exfalso.
 pose proof (MatchRobPath.bounds _ _ _ _ _ _ E) as [_ W].
 assert (K:there s b (Z.of_nat n) r l).
 { split;[exact T|]. split;[lia|]. split;[lia|]. split;[exact O|exact Q]. }
 assert (C:there s a (Z.of_nat m+1) r l).
 { destruct G as [[-> ->]|(D0&->&x&Dx&Gx&Tx)].
   - replace (Z.of_nat m+1) with (Z.of_nat (S m)) by lia. exact K.
   - destruct (idle _ _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ b L ltac:(lia)) (proj2 Dx) Gx K) as [Clear Old].
     destruct Tx as [[-> Eq]|Bad];[now rewrite Eq in Old|congruence]. }
 pose proof (MatchRobPath.bounds _ _ _ _ _ _ D) as [_ W0].
 pose proof (PipelineAdjacentHistory.previous init env s a _ _ _ (WbRobRetained.prefix _ _ _ _ a L ltac:(lia)) C ltac:(lia)) as Prior.
 replace (Z.of_nat m+1-1) with (Z.of_nat m) in Prior by lia. rewrite X in Prior. injection Prior as ->. congruence.
Qed.
End PipelineAdjacentSeam.
