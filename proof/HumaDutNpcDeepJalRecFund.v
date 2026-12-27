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

From Huma Require Import HumaDutNpcDeepJalRecRank HumaDutNpcDeepJalIbAgeStock.
Import NpcDeepJalRecRank.

From Huma Require Import HumaDutNpcDeepJalRecBefore HumaDutNpcDeepJalIbAgeGate HumaDutNpcDeepJalIbAgeCounter HumaDutNpcDeepJalIbAgeShift
 HumaDutNpcDeepJalIbAgeCommit HumaDutRobDoneRecovery HumaDutRobDoneCursor HumaDutRobDoneCapacity.
Import NpcDeepJalRecBefore NpcDeepJalIbAgeSpace.

From Huma Require Import HumaDutNpcDeepJalRecBudget HumaDutNpcDeepJalRecSource HumaDutNpcDeepJalRecCount
 HumaDutNpcDeepJalRecInterval HumaDutNpcDeepJalIbAgeReserve HumaDutNpcDeepJalIbAgeBound HumaDutNpcDeepJalIbAgeGeneration
 HumaDutWbRobGeneration HumaDutPipelineResident HumaDutRobDoneHistory HumaDutStqFastTypeQBBirth HumaDutStqFastTypeQRRepair
 HumaDutStqFastTypeQREdge HumaDutNpcDeepJalRecRoute HumaDutNpcDeepJalRecFetch HumaDutRobDoneProgress.
Import NpcDeepJalRecBudget NpcDeepJalRecSource NpcDeepJalRecInterval NpcDeepJalRecCount NpcDeepJalIbAgeReserve.
Module NpcDeepJalRecFund.
Definition initialized env s k:=forall b,(b<=k)%nat -> start env s b -> ok (cycle s b).
Theorem funded init env s k t m a h i:
 DutTrace.legal init env s k -> NpcDeepJalRecRank.valid env s k -> initialized env s k ->
 (S t<k)%nat -> NpcDeepLifeWindow.running env s (S t) ->
 RobEnqueue.active (cycle s (S t)) m -> rename_time env s (S t)=Some a ->
 NpcDeepJalIbQueue.origin s a m=Some(h,i) -> enough s h t m.
Proof.
 intros L V Y T R E A I.
 pose proof (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) as P.
 destruct (latest _ _ _ _ P) as (b&B&X).
 destruct (arrive init env s (S t) b m a h i P B (proj1 X) E A I) as ([H U]&_).
 assert (W:forall x,(b<=x<=S t)%nat -> NpcDeepLifeWindow.running env s x).
 { intros x J. destruct (Nat.eq_dec x (S t));[subst;exact R|exact (proj1 (regular _ _ _ _ _ P X x ltac:(lia)))]. }
 pose proof (NpcDeepJalRecBefore.earlier init env s k b h L V B (S t) m a i
   (conj (proj1 X) T) E A I W) as D.
 pose proof (Y b ltac:(lia) B) as Q.
 pose proof (proj2 (account init env s k b h L V B Q ltac:(split;[lia|intros;apply (proj2 X);lia]) ltac:(lia))) as K.
 unfold enough,cost,balanced,ok in *. lia.
Qed.
Theorem reserve init env s k t m a h i n:
 DutTrace.legal init env s k -> NpcDeepJalRecRank.valid env s k -> initialized env s k ->
 WbRobGeneration.origin env s k n t m -> rename_time env s (S t)=Some a ->
 NpcDeepJalIbQueue.origin s a m=Some(h,i) ->
 exists x,RobProgress.address (cycle s k) x=Z.of_nat n /\ credit s h k x.
Proof.
 intros L V Y O A I.
 pose proof (proj1 (proj1 O)) as T. pose proof (proj1 (proj2 O)) as E.
 pose proof (NpcDeepJalIbAgeGeneration.running _ _ _ _ _ (proj1 O)) as W.
 pose proof (W (S t) ltac:(lia)) as R.
 pose proof (funded _ _ _ _ _ _ _ _ _ L V Y T R E A I) as F.
 pose proof (WbRobRetained.prefix _ _ _ _ (S(S t)) L ltac:(lia)) as P.
 pose proof (NpcDeepJalIbAgeStock.reserve init env s t m a h i P E R A I F) as D.
 destruct (enter init env s (S t) m P R E) as [B X].
 unfold row,cycle in B. rewrite (proj2 (proj2 O)),Nat2Z.id in B.
 refine (kept init env s h (S(S t)) k (NpcDeepJalIbAgeReserve.distance (cycle s (S t)) m) n
   L ltac:(lia) ltac:(intros;apply W;lia) _ B (conj X D)).
 intros q Q. exact (PipelineResident.generation _ _ _ _ _ _ _ L O q ltac:(lia)).
Qed.
End NpcDeepJalRecFund.
