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
Module NpcDeepJalIbAgeGuard.
Import NpcDeepJalIbAgePrefix NpcDeepJalIbAgeReserve.
Definition reserved s h t m:=
 ends (cycle s (S(S t))) (distance (cycle s (S t)) m)<=older s h (S(S t)).
Definition holds s t m v:=
 forall q,(S(S t)<=q<v)%nat -> NpcDeepLifeWindow.holds (cycle s q) (row (cycle s (S t)) m).
Lemma older_from_rob init env s k t m h v:
 DutTrace.legal init env s k -> (S t<k)%nat -> RobEnqueue.active (cycle s (S t)) m ->
 (forall x,(S t<=x<k)%nat -> NpcDeepLifeWindow.running env s x) ->
 (v<=k)%nat -> reserved s h t m -> holds s t m v -> 0<=older s h v.
Proof.
 intros L T E W V R H.
 pose proof (WbRobRetained.prefix _ _ _ _ (S(S t)) L ltac:(lia)) as P.
 destruct (enter init env s (S t) m P (W (S t) ltac:(lia)) E) as [A B].
 destruct (Nat.le_gt_cases (S(S t)) v) as [I|I].
 - destruct (kept init env s h (S(S t)) v _ _
     (WbRobRetained.prefix _ _ _ _ v L V) I ltac:(intros;apply W;lia) H A (conj B R)) as (x&_&_&Y).
   pose proof (RobTally.range (last (cycle s v)) (Z.to_nat x)). unfold ends in Y. lia.
 - pose proof (older_le s h v (S(S t)) ltac:(lia)).
   pose proof (RobTally.range (last (cycle s (S(S t)))) (Z.to_nat (distance (cycle s (S t)) m))).
   unfold reserved,ends in R. lia.
Qed.
Definition stable env s k t m:=
 forall a h i,rename_time env s (S t)=Some a -> NpcDeepJalIbQueue.origin s a m=Some (h,i) ->
 forall v,(a<v<k)%nat -> 64<NpcDeepJalIbAgeRestart.span s h (S a) v+alloc (cycle s v) ->
 (0<=older s h v \/ reserved s h t m /\ holds s t m v) /\
 (forall x,(S t<=x<v)%nat -> flag (cycle s x) 236994=true -> 0<groups s h (S x)).
Theorem protect init env s k t m:
 DutTrace.legal init env s k -> (S t<k)%nat -> RobEnqueue.active (cycle s (S t)) m ->
 (forall x,(S t<=x<k)%nat -> NpcDeepLifeWindow.running env s x) ->
 stable env s k t m -> NpcDeepJalIbAgeBound.stable env s k t m.
Proof.
 intros L T E W G a h i A O v V M.
 destruct (G a h i A O v V M) as [[B|[C D]] Y];split;auto.
 exact (older_from_rob init env s k t m h v L T E W ltac:(lia) C D).
Qed.
Theorem previous env s k t m:
 NpcDeepJalIbAgeBound.stable env s k t m -> stable env s k t m.
Proof. intros G a h i A O v V M. destruct (G a h i A O v V M);auto. Qed.
Theorem allocation init env s k l t m:DutTrace.legal init env s k ->
 RobEnqueue.active (cycle s (S t)) m -> NpcDeepPickAssignment.path s t m k l ->
 GprOriginMatch.insn (packet s t m) mod 128=111 -> stable env s k t m ->
 evidence env s k (packet s t m).
Proof.
 intros L E (i&B&W&R) J S0.
 pose proof (proj1 B) as T. pose proof (proj1 (proj2 B)) as I.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (NpcDeepLifeRow.duration _ _ _ _ _ _ L B (NpcDeepBackRead.current _ _ l _ H I R)) as U.
 exact (NpcDeepJalIbAgeBound.allocation init env s k l t m L E (ex_intro _ i (conj B (conj W R))) J
    (protect init env s k t m L ltac:(lia) E U S0)).
Qed.
End NpcDeepJalIbAgeGuard.
