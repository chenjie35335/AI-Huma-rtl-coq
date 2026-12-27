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

From Huma Require Import HumaDutNpcDeepJalIbAgeCommit HumaDutNpcDeepJalIbAgeSpace.
Import NpcDeepJalIbAgeCommit NpcDeepJalIbAgeSpace.

From Huma Require Import HumaDutNpcDeepJalIbAgeCounter HumaDutNpcDeepJalIbAgeGate.

From Huma Require Import HumaDutNpcDeepJalIbAgeLedger HumaDutNpcDeepJalIbAgeRestart.
Import NpcDeepJalIbAgeLedger.

From Huma Require Import HumaDutNpcDeepJalIbAgeLast HumaDutRobDoneSpan HumaDutRobDonePhysical HumaDutRobDoneCursor HumaDutRobDoneOccupancy HumaDutRobDoneProgress.

From Huma Require Import HumaDutNpcDeepJalIbAgeMark HumaDutNpcDeepJalIbAgeField HumaDutSqNextFields HumaDutNpcDeepJalIbAgePrefix
 HumaDutWbRobEdge HumaDutRobDoneCapacity HumaDutRobDoneRecovery HumaDutNpcDeepLifeWindow HumaDutRobDoneOrigin HumaDutRobDoneStep.

From Huma Require Import HumaDutNpcDeepJalIbAgeKeep HumaDutRobDoneBase.

From Huma Require Import HumaDutNpcDeepJalIbAgeShift HumaDutRobDoneDispatch HumaDutRobDoneRoom.

From Huma Require Import HumaDutNpcDeepJalIbAgeReserve HumaDutNpcDeepJalIbAgeBound.

From Huma Require Import HumaDutNpcDeepJalIbAgeGuard HumaDutPipelineResident HumaDutWbRobGeneration HumaDutRobDoneHistory.
Module NpcDeepJalIbAgeGeneration.
Import NpcDeepJalIbAgeGuard NpcDeepJalIbAgeReserve.
Definition stable env s k t m:=
 forall a h i,rename_time env s (S t)=Some a -> NpcDeepJalIbQueue.origin s a m=Some (h,i) ->
 forall v,(a<v<k)%nat -> 64<NpcDeepJalIbAgeRestart.span s h (S a) v+alloc (cycle s v) ->
 (0<=older s h v \/ reserved s h t m) /\
 (forall x,(S t<=x<v)%nat -> flag (cycle s x) 236994=true -> 0<groups s h (S x)).
Lemma previous env s k t m:NpcDeepJalIbAgeBound.stable env s k t m -> stable env s k t m.
Proof. intros G a h i A O v V M. destruct (G a h i A O v V M);auto. Qed.
Lemma running env s k n t:RobHistory.continuous env s (S t) k n ->
 forall x,(S t<=x<k)%nat -> NpcDeepLifeWindow.running env s x.
Proof.
 intros (_&U&_) x X. destruct (U x X) as ([_ P]&F&_). split;[|exact F].
 change (sfind 2 (env x)=value 1 1) in P. unfold powered,flag,word. rewrite P. reflexivity.
Qed.
Theorem protect init env s k t m:
 DutTrace.legal init env s k ->
 RobEnqueue.active (cycle s (S t)) m ->
 RobHistory.continuous env s (S t) k (row (cycle s (S t)) m) ->
 stable env s k t m -> NpcDeepJalIbAgeBound.stable env s k t m.
Proof.
 intros L E O G.
 refine (NpcDeepJalIbAgeGuard.protect init env s k t m L (proj1 O) E (running _ _ _ _ _ O) _).
 intros a h i A Q v V M. destruct (G a h i A Q v V M) as [[B|B] Y];split;auto.
 right. split;[exact B|]. intros q U. apply (PipelineResident.held _ _ _ _ _ _ L O);lia.
Qed.
Theorem origin init env s k n t m:
 DutTrace.legal init env s k -> WbRobGeneration.origin env s k n t m ->
 stable env s k t m -> NpcDeepJalIbAgeBound.stable env s k t m.
Proof.
 intros L [O [E X]]. refine (protect init env s k t m L E _).
 unfold row,cycle,MatchReplay.at_cycle. rewrite X,Nat2Z.id. exact O.
Qed.
Theorem intact init env s k n t m:
 DutTrace.legal init env s k -> WbRobGeneration.origin env s k n t m ->
 stable env s k t m -> NpcDeepJalIbAgeOrigin.stable env s k t m.
Proof.
 intros L O G. pose proof (origin _ _ _ _ _ _ _ L O G) as A.
 pose proof (running _ _ _ _ _ (proj1 O)) as W. destruct O as [[T _] [E _]].
 pose proof (NpcDeepJalIbAgeBound.protect _ _ _ _ t m L ltac:(lia) E W A) as H.
 pose proof (NpcDeepJalIbAgeRestart.protect _ _ _ _ t m L ltac:(lia) E W H) as F.
 exact (NpcDeepJalIbAgeCover.protect _ _ _ _ t m L ltac:(lia) E W F).
Qed.
End NpcDeepJalIbAgeGeneration.
