From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWalkNextIqArray.
Import MatchFtqBus WalkIq.
From Huma Require Import HumaDutWalkNextIqMask HumaDutStqPack.
From Huma Require Import HumaDutWalkNextIqRead HumaDutArbBus HumaDutLoadCore HumaDutStqWrite HumaDutWalkNextIqFlat.
Import ArbBus LoadLogic.
From Huma Require Import HumaDutNpcDeepJalIqFields HumaDutNpcDeepFormats HumaDutNpcNextDirect HumaDutStatusBits HumaDutNpcNextField
 HumaDutArb HumaDutArbGate HumaDutNpcDeepIqBranch HumaDutNpc HumaDutCsrIrq HumaDutExMulMask.
Import ReadZero NpcDeepJalIqFields.
From Huma Require Import HumaDutNpcDeepJalIqPins HumaDutWbRobMask.
Import NpcDeepJalIqPins.
From Huma Require Import HumaDutNpcDeepJalIqCircuit.
Import NpcDeepJalIqCircuit.
From Huma Require Import HumaDutNpcDeepJalIqOffset HumaDutNpcDeepJalIqOrigin
 HumaDutNpcDeepJalIqTrace HumaDutNpcDeepJalIqGroup HumaDutMatchFront HumaDutWalkNextIqOrigin HumaDutWbRobRetained
 HumaDutNpcDeepJalPdControl HumaDutNpcDeepJalPdKind HumaDutNpcDeepJalPdVote HumaDutNpcDeepJalPdTarget HumaDutNpcDeepJalPdFirst
 HumaDutNpcDeepJalFifoBase HumaDutNpcDeepJalPath HumaDutNpcDeepJalFront HumaDutNpcDeepPickAssignment HumaDutRobDoneExecute
 HumaDutRobDoneEnqueue HumaDutGprOriginMatch HumaDutMatchExtract HumaDutMatchSource HumaDutStq HumaDutMatchDecodeBus.
Import MatchFront NpcDeepJalIqOrigin.
From Huma Require Import HumaDutNpcDeepJalIqClass HumaDutNpcDeepJalPdVector HumaDutReadRoute
 HumaDutNpcNextCond HumaDutRobDoneGrant HumaDutReclaim.
From Huma Require Import HumaDutNpcDeepJalFifoMux HumaDutNpcDeepJalFifoTrace HumaDutNpcDeepJalFifoBits HumaDutNpcDeepJalFifoEdge
 HumaDutPclenFifoRead HumaDutMatchHold HumaDutPclenFifoBus HumaDutPclenFifoData HumaDutFrontValidPins.
From Huma Require Import HumaDutNpcDeepJalIqStop HumaDutNpcDeepJalIqKeep.
Import NpcDeepJalIqStop NpcDeepJalIqKeep.
From Huma Require Import HumaDutNpcDeepJalIqHeld HumaDutNpcDeepJalIqInstr HumaDutMatchFtqEdge HumaDutMatchFtqMask.
From Huma Require Import HumaDutNpcDeepJalIbFire HumaDutMatchPipe HumaDutMatchLatch HumaDutMatchPipeEdge.
Import ExMulMask.
From Huma Require Import HumaDutNpcDeepJalIbEntry HumaDutRobFlags HumaDutWbRobReflect.
Import NpcDeepJalIbFire NpcDeepJalIbEntry WbRobReflect.
From Huma Require Import HumaDutNpcDeepJalIbMux.
Import NpcDeepJalIbMux.
From Huma Require Import HumaDutNpcDeepJalIbTable HumaDutNpcDeepJalIbSelected HumaDutNpcDeepJalIbArray HumaDutNpcDeepJalIbRead.
Import NpcDeepJalIbTable NpcDeepJalIbSelected.
From Huma Require Import HumaDutNpcDeepJalIbLayout HumaDutNpcDeepJalIbBank.
Import NpcDeepJalIbLayout NpcDeepJalIbBank.
From Huma Require Import HumaDutNpcDeepJalIbEdge.
Import NpcDeepJalIbEdge MatchDecodeBus.
From Huma Require Import HumaDutNpcDeepJalIbQueue HumaDutFrontPacket HumaDutMatchFtqOrigin HumaDutMatchReplay.
Import NpcDeepJalIbQueue MatchPipeEdge NpcDeepJalPath.
From Huma Require Import HumaDutRobDoneTally.
From Huma Require Import HumaDutNpcDeepJalIbRank HumaDutSqCursor.
Import NpcDeepJalIbRank.
From Huma Require Import HumaDutNpcDeepJalIbCompare HumaDutNpcDeepJalIbOrigin.
Import NpcDeepJalIbCompare NpcDeepJalIbOrigin.
From Huma Require Import HumaDutNpcDeepJalIbUnique HumaDutStqFastTypeQBOrigin HumaDutStqFastTypeQBPack HumaDutStqFastTypeQBPrefix HumaDutStqFastTypeQBFire HumaDutGprPositivePins.
From Huma Require Import HumaDutNpcDeepJalIbAgeMatch.
Import NpcDeepJalIbAgeMatch.
From Huma Require Import HumaDutNpcDeepJalIbAgeReduce.
Import NpcDeepJalIbAgeReduce.
From Huma Require Import HumaDutNpcDeepJalIbAgePush.
Import NpcDeepJalIbAgePush.
From Huma Require Import HumaDutNpcDeepJalIbAgeDepth.
Import NpcDeepJalIbAgeDepth.
From Huma Require Import HumaDutNpcDeepJalIbAgePop.
Import NpcDeepJalIbAgePop.
From Huma Require Import HumaDutNpcDeepJalIbAgeNext.
Import NpcDeepJalIbAgeNext.
From Huma Require Import HumaDutNpcDeepJalIbAgeLive.
Import NpcDeepJalIbAgeLive.
From Huma Require Import HumaDutNpcDeepJalIbAgeOrigin HumaDutFrontTail HumaDutNpcDeepBackLeast.
From Huma Require Import HumaDutNpcDeepJalIbAgeCapacity.
Import NpcDeepJalIbAgeCapacity.
From Huma Require Import HumaDutNpcDeepJalIbAgeTail.
Import NpcDeepJalIbAgeTail.
From Huma Require Import HumaDutNpcDeepJalIbAgeDistance HumaDutStqFastTypeQBNoKill HumaDutStqFastTypeQBSpan.
Import NpcDeepJalIbAgeDistance.
From Huma Require Import HumaDutNpcDeepJalIbAgeLaunch.
Import NpcDeepJalIbAgeLaunch.
From Huma Require Import HumaDutNpcDeepJalIbAgeCover HumaDutNpcDeepLifeRow HumaDutNpcDeepBackRead.

From Huma Require Import HumaDutNpcDeepJalRecPosition HumaDutNpcDeepJalRecPop HumaDutNpcDeepJalRecOrder HumaDutNpcDeepJalRecBypass.
Import NpcDeepJalRecPosition.

From Huma Require Import HumaDutNpcDeepJalRecFinal HumaDutNpcDeepJalRecStrict
 HumaDutNpcDeepJalIbAgePrefix HumaDutNpcDeepJalIbAgeSupply HumaDutNpcDeepJalIbAgeGuard HumaDutNpcDeepJalIbAgeLedger
 HumaDutNpcDeepJalIbAgeSpace HumaDutNpcDeepLifeWindow HumaDutRobDoneBase HumaDutRobDoneOccupancy HumaDutRobDoneDispatch
 HumaDutStqFastTypeQBDispatchOrder HumaDutStqFastTypeQBOrder.
Import NpcDeepJalRecFinal NpcDeepJalIbAgePrefix NpcDeepJalIbAgeSupply.
Module NpcDeepJalRecRank.
Definition debit s j x:=last (cycle s (S j))
 (Z.to_nat (Done.count (cycle s j)-RobOccupancy.used (cycle s j))+x).
Definition end_at s j m:=debit s j (Z.to_nat (RobEnqueue.rank (cycle s j) m)).
Definition valid env s k:=
 forall t m a h q,(S t<k)%nat -> NpcDeepLifeWindow.running env s (S t) ->
 RobEnqueue.active (cycle s (S t)) m -> rename_time env s (S t)=Some a ->
 NpcDeepJalIbQueue.origin s a m=Some (h,q) -> end_at s (S t) m=true -> final (cycle s h) q.
Definition cost s j m:=input_count s j+appended s j (RobEnqueue.rank (cycle s j) m).
Lemma entry d s j r v:observed d (cycle s j) ->
 0<=r<=RobOccupancy.incoming (cycle s j) -> 0<=v<appended s j r ->
 exists m,RobEnqueue.active (cycle s j) m /\ RobEnqueue.rank (cycle s j) m<r /\
 end_at s j m=true /\ cost s j m=input_count s j+v.
Proof.
 intros H R V. set (st:=cycle s j) in *.
 destruct (RobEnqueue.onto (debit s j) (Z.to_nat r) v V) as (x&X&L&T).
 rewrite (RobTally.incoming _ _ H) in R.
 destruct (RobEnqueue.onto (RobTally.take st) 8 (Z.of_nat x) ltac:(lia)) as (m&M&A&E).
 change (RobEnqueue.rank st m=Z.of_nat x) in E.
 exists m. split;[exact (conj M A)|]. split;[fold st;lia|].
 unfold end_at,cost. fold st. rewrite E,Nat2Z.id. split;[exact L|].
 unfold appended. cbv zeta. rewrite Nat2Z.id. exact (f_equal (Z.add (input_count s j)) T).
Qed.
Lemma earlier init env s j b v:
 DutTrace.legal init env s j -> (b<=j)%nat -> input_count s b<=v<input_count s j ->
 exists u m,(b<=u<j)%nat /\ RobEnqueue.active (cycle s u) m /\ end_at s u m=true /\ cost s u m=v.
Proof.
 induction j as [|j IH];intros L B V;[assert (b=O) by lia;subst;lia|].
 assert (K:(b<=j)%nat) by (destruct (Nat.eq_dec b (S j));[subst;lia|lia]).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Z_lt_ge_dec v (input_count s j)) as [I|I];[destruct (IH P K ltac:(lia)) as (u&m&U&W);exists u,m;auto;split;[lia|exact W]|].
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 cbn [input_count] in V.
 pose proof (RobTally.incoming d (cycle s j) H) as X.
 pose proof (RobTally.range (RobTally.take (cycle s j)) 8) as Y.
 destruct (entry d s j (RobOccupancy.incoming (cycle s j)) (v-input_count s j) H ltac:(lia) ltac:(lia))
    as (m&A&_&U&T).
 exists j,m. split;[lia|]. split;[exact A|]. split;[exact U|lia].
Qed.
Theorem previous init env s j b n v:
 DutTrace.legal init env s j -> (b<=j)%nat -> RobEnqueue.active (cycle s j) n ->
 input_count s b<=v<cost s j n ->
 exists u m,(b<=u)%nat /\ StqFastTypeQBOrder.younger u m j n /\
 RobEnqueue.active (cycle s u) m /\ end_at s u m=true /\ cost s u m=v.
Proof.
 intros L B E V. destruct (Z_lt_ge_dec v (input_count s j)) as [I|I].
 - destruct (earlier init env s j b v L B ltac:(lia)) as (u&m&U&W).
   exists u,m. split;[lia|]. split;[left;lia|exact W].
 - destruct (Frame.at_edge _ _ _ _ L) as [d H].
   pose proof (proj1 (RobEnqueue.position d (cycle s j) H _ E)) as P.
   unfold cost in V.
   destruct (entry d s j (RobEnqueue.rank (cycle s j) n) (v-input_count s j) H ltac:(lia) ltac:(lia))
      as (m&A&D&U&T).
   exists j,m. split;[exact B|]. split.
   + right. split;[reflexivity|].
     destruct (Nat.lt_trichotomy m n) as [X|[X|X]];[exact X|subst;lia|].
     pose proof (RobEnqueue.ordered _ _ _ X (proj2 E)). unfold RobEnqueue.rank in D. lia.
   + split;[exact A|]. split;[exact U|lia].
Qed.
End NpcDeepJalRecRank.
