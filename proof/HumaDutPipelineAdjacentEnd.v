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
Module PipelineAdjacentEnd.
Import NpcDeepJalIbAgeLive NpcDeepJalIbAgeNext MatchFtqRead PipelineAdjacentRank NpcDeepJalIbAgePop.
Definition flushed env s j i a b :=
 exists x t m,(a<x<b)%nat /\ WbRobGeneration.origin env s j (RobPhysical.index (cycle s j) i) t m /\
 (S t<x<j)%nat /\ clear (cycle s x)=true /\
 StqFastTypeQBBirth.slot (cycle s x)=RobPhysical.index (cycle s j) i /\
 forall k,(x<k<b)%nat -> running env s k=true /\ pop (cycle s k)=0.
Lemma uninterrupted init env s j i a m b n:
 DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j -> (i<7)%nat ->
 ContGate.rst (cycle s j)=true -> ContGate.active (cycle s j) (S i)=true ->
 MatchRobPath.retired env s j i=Some(a,m) -> MatchRobPath.retired env s j (S i)=Some(b,n) ->
 (forall k,(a<=k<b)%nat -> running env s k=true) \/ flushed env s j i a b.
Proof.
 intros L N I R A D0 E0.
 destruct (PipelineAdjacentRob.pair _ _ _ _ i L N ltac:(lia) R A) as (t&m'&u&n'&P&Q&O).
 destruct (PipelineAdjacentOrigin.from_slot _ _ _ _ L N i _ _ ltac:(lia) P) as [V (a'&X&D)].
 destruct (PipelineAdjacentOrigin.from_slot _ _ _ _ L N (S i) _ _ ltac:(lia) Q) as [W (b'&Y&E)].

 rewrite D0 in D. rewrite E0 in E. injection D as <- <-. injection E as <- <-.
 destruct (PipelineAdjacentRepair.split_path _ _ _ _ _ _ _ _ _ _ _ _ L P Q O X Y) as [S0|(x&K&C&Slot&Y0&M)].
 - left. intros k B.
   pose proof (StqFastTypeQBTime.rename_bound _ _ _ _ Y) as U.
   destruct (S0 k ltac:(lia)) as (G&F&J).
   pose proof (proj1 (proj1 Q)) as T.
   destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ k L ltac:(lia))) as [d H].
   pose proof (CsrIrq.lor _ _ H 108109 288 75 89879 236994 _ _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto)) (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto))) as Z.
   unfold running,clear,cycle. rewrite G,(ReadRoute.bit_value _ _ _ _ Z),F,J. reflexivity.
 - right. exists x,t,m. pose proof (StqFastTypeQBTime.rename_bound _ _ _ _ X).
   pose proof (StqFastTypeQBTime.rename_bound _ _ _ _ Y). pose proof (proj1 (proj1 Q)).
   split;[lia|]. split;[exact P|]. split;[lia|]. exact (conj C (conj Slot Y0)).
Qed.

Definition repaired env s j i:=
 exists a m b,MatchRobPath.retired env s j i=Some (a,m) /\
 MatchRobPath.retired env s j (S i)=Some (b,O) /\ flushed env s j i a b.
Lemma stop init env s j i h:
 DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j -> (i<7)%nat ->
 ContGate.rst (cycle s j)=true -> ContGate.active (cycle s j) (S i)=true ->
 ftq (cycle s j) i<>ftq (cycle s j) (S i) ->
 MatchFtqOrigin.last_write s j (ftq (cycle s j) i) h ->
 NpcDeepJalIbAgePush.push (cycle s h)=lane (cycle s j) i+1 \/ repaired env s j i.
Proof.
 intros L N I R A F H.
 destruct (PipelineAdjacentBoundary.pair _ _ _ _ _ L N I R A) as (a&m&b&n&U&V&D&E&Y&Z&G).
 destruct (PipelineAdjacentSeam.chosen_at _ _ _ _ _ _ _ L U D Y) as (r&S0&T&M&X).
 destruct (PipelineAdjacentSeam.chosen_at _ _ _ _ _ _ _ L V E Z) as (g&S1&T1&P&O).
 destruct S1 as (_&Second&_).
 destruct (PipelineAdjacentPredecessor.earlier _ _ _ _ _ _ _ _ L S0) as ((k&t&p&W0)&Q&Lower&_).
 assert (r=h).
 { destruct H as (B&C&B0). destruct W0 as (_&_&_&(B'&C'&B0')&_).
   destruct (Nat.lt_trichotomy r h) as [K|[K|K]];auto.
   - rewrite (B0' h ltac:(lia)) in C. discriminate.
   - rewrite (B0 r ltac:(lia)) in C'. discriminate. }
 subst r. destruct S0 as (_&First&_&_&Bound&_).
 set (l:=lane (cycle s j) i) in *.
 destruct (Z.eq_dec (NpcDeepJalIbAgePush.push (cycle s h)) (l+1)) as [B|B];[now left|].
 pose proof (MatchRobPath.bounds _ _ _ _ _ _ D) as [_ D0].
 pose proof (MatchRobPath.bounds _ _ _ _ _ _ E) as [_ E0].
 destruct (PipelineAdjacentNeighbor.following _ _ _ a (Z.of_nat m) h l
   (WbRobRetained.prefix _ _ _ _ a L ltac:(lia)) T ltac:(lia) ltac:(lia) ltac:(lia) X Q) as [Size After].
 assert (Diff:h<>g) by congruence.
 destruct G as [[-> ->]|(AB&->&x&Sx&Gx&Tx)].
 - rewrite Nat2Z.inj_succ in O. unfold Z.succ in O. congruence.
 - destruct (uninterrupted _ _ _ _ _ _ _ _ _ L N I R A D E) as [Run|Clear].
   2:{ right. exists a,m,b. auto. }
   destruct Tx as [[-> Eq]|C].
   + rewrite <-Eq in Size,After.
     pose proof (proj2 (PipelineAdjacentNeighbor.continuous _ _ _ a b h
       (WbRobRetained.prefix _ _ _ _ b L ltac:(lia)) ltac:(lia) Run Gx Size After)) as Same.
     change (PipelineAdjacentPosition.row s b 0=Some g) in O. congruence.
   + specialize (Run x Sx). unfold running in Run. rewrite C,andb_false_r in Run;discriminate.
Qed.
Theorem terminal init env s j i:
 DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j -> (i<7)%nat ->
 ContGate.rst (cycle s j)=true -> ContGate.active (cycle s j) (S i)=true ->
 ftq (cycle s j) i<>ftq (cycle s j) (S i) ->
 forall h,MatchFtqOrigin.last_write s j (ftq (cycle s j) i) h ->
 lane (cycle s j) i=7 \/ on (cycle s h) (S (Z.to_nat (lane (cycle s j) i)))=false \/ repaired env s j i.
Proof.
 intros L N I R A F h H.
 destruct (stop _ _ _ _ _ h L N I R A F H) as [E|C];[|now right;right].
 destruct (PipelineAdjacentBoundary.pair _ _ _ _ _ L N I R A) as (a&m&b&n&U&V&D&_).
 destruct (get _ _ _ _ _ _ _ L U D) as (r&S0).
 destruct (PipelineAdjacentPredecessor.earlier _ _ _ _ _ _ _ _ L S0) as ((k&t&p&W0)&Q&Lower&_).
 assert (r=h).
 { destruct H as (B&C&B0). destruct W0 as (_&_&_&(B'&C'&B0')&_).
   destruct (Nat.lt_trichotomy r h) as [K|[K|K]];auto.
   - rewrite (B0' h ltac:(lia)) in C. discriminate.
   - rewrite (B0 r ltac:(lia)) in C'. discriminate. }
 subst r. destruct S0 as (_&_&_&_&Bound&P&_).
 set (l:=lane (cycle s j) i) in *.
 destruct (Z.eq_dec l 7);[now left|]. right;left.
 destruct (on (cycle s h) (S (Z.to_nat l))) eqn:Y;[|reflexivity].
 unfold NpcDeepJalIbAgePush.push in E. destruct (flag _ _);[|lia].
 pose proof (strict _ (Z.to_nat l) (S (Z.to_nat l)) ltac:(lia) P).
 pose proof (strict _ (S (Z.to_nat l)) 8%nat ltac:(lia) Y).

 pose proof (PipelineAdjacentCursor.packed _ _ _ _ _ _ _ _ _ (Z.to_nat l) L W0 ltac:(lia) P). lia.
Qed.
End PipelineAdjacentEnd.
