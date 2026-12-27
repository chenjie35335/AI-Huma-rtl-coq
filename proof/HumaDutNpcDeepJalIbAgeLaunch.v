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
Module NpcDeepJalIbAgeLaunch.
Lemma normal d st:observed d st -> StqFastTypeQBNoKill.steady st -> clear st=false.
Proof.
 intros H [X Y]. pose proof (CsrIrq.lor _ _ H 108109 288 75 89879 236994 _ _ ltac:(vm_compute;reflexivity)
  (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto)) (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto))) as Q.
 unfold clear. rewrite (ReadRoute.bit_value _ _ _ _ Q),X,Y. reflexivity.
Qed.
Theorem launch init env s a m h i: DutTrace.legal init env s (S a) -> (0<a)%nat -> (m<8)%nat ->
 running env s a=true -> StqFastTypeQBPack.lane (cycle s a) m=true ->
 NpcDeepJalIbQueue.origin s a m=Some(h,i) ->
 safe s h (S a) (size (cycle s a)+push (cycle s a)-Z.of_nat m).
Proof.
 intros L A M Y V O. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 pose proof (room d (cycle s a) H _ M V) as W.
 pose proof (proj1 (regSize d (cycle s a) H)) as B.
 pose proof (NpcDeepJalIbAgePush.range (cycle s a)) as R.
 pose proof (NpcDeepJalIbAgeTail.count d (cycle s a) H) as F.
 destruct (distance _ _ _ _ _ _ _ P A M V O) as [->|D].
 - assert (Z:alloc (cycle s a)=1).
   { unfold real in W. unfold NpcDeepJalIbQueue.origin in O. cbv zeta in O.
     destruct (NpcDeepJalIbQueue.bypass _) eqn:E.
     - destruct (RobEnqueue.onto (on (cycle s a)) 8 0
        ltac:(unfold push in W;destruct (flag _ _) eqn:K;[unfold NpcDeepJalIbRank.count in W;lia|lia])) as (n&N&G&_).
       assert (J:flag (cycle s a) 108053=true).
       { unfold push in W. destruct (flag _ _);[reflexivity|lia]. }
       pose proof (firing d (cycle s a) _ H N) as Y0. rewrite J,G in Y0.
       pose proof (proj2 (allocated d (cycle s a) H (Z.of_nat n) ltac:(lia) Y0)) as Z0.
       unfold MatchFtqEdge.writes in Z0. apply andb_true_iff in Z0 as [Z0 _].
       unfold alloc;rewrite Z0;reflexivity.
     - destruct (NpcDeepJalIbQueue.last _ _ _) eqn:T;[|discriminate]. inversion O;subst.
       destruct (Stq.on_trace _ _ _ _ P) as [e [K U]].
       destruct (NpcDeepJalIbQueue.issue e (cycle s a) m K U M) as [Z0 _].
       pose proof (proj1 (NpcDeepJalIbQueue.history _ _ _ _ _ _ P Z0 T));lia. }
   unfold real in W. split;[lia|]. rewrite clock,Z.
   assert (Z0:age s a a=0) by (unfold age;lia).
   split;[destruct (NpcDeepJalIbQueue.bypass _);lia|]. split;[reflexivity|].
   split;[unfold reaches;rewrite (next _ _ _ _ L Y),clock,Z0,Z.add_0_l;reflexivity|unfold intact;intros;lia].
 - assert (C:size (cycle s a)<=64) by (destruct a;[lia|exact (cap _ _ _ _ P)]).
   pose proof (bound d (cycle s a) H C). exact (step _ _ _ _ _ _ (size (cycle s a)+push (cycle s a)-Z.of_nat m) L Y D ltac:(lia) ltac:(lia)).
Qed.
End NpcDeepJalIbAgeLaunch.
