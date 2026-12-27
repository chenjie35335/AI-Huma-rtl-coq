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

From Huma Require Import HumaDutNpcDeepJalRecFund HumaDutNpcDeepLifeWait HumaDutNpcDeepJointNext HumaDutRobDoneRoom.
Import NpcDeepJalRecFund NpcDeepJalIbAgeLedger.

From Huma Require Import HumaDutNpcDeepJalRecCut HumaDutNpcDeepJalRecControl.

From Huma Require Import HumaDutNpcDeepJalIbAgeRestart HumaDutNpcDeepJalRecAll HumaDutNpcDeepJalPath HumaDutNpcDeepJalDirect HumaDutNpcDeepJalFront
 HumaDutNpcDeepJalIqControl HumaDutNpcDeepJalFifoControl HumaDutNpcDeepJalPdVote HumaDutNpcDeepJalWriteControl
 HumaDutNpcDeepTagUnited HumaDutMatchSource HumaDutStq HumaDutMatchExtract HumaDutNpcDeepTagEdge
 HumaDutStqFastTypeQBPositive HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBUnited HumaDutRobDonePacket
 HumaDutRobDoneExecute HumaDutRobDoneIssue HumaDutGprOriginMatch.


From Huma Require Import HumaDutNpcDeepJalRecDirect HumaDutStqFastTypeQBReleasePath HumaDutStqFastTypeQBCpControl
 HumaDutStqFastTypeQBCpFlush.
Module NpcDeepJalRecRelease.
Theorem reduce init env s j : DutTrace.legal init env s j ->
 StqFastTypeQPlain.no_atomic s j -> NpcDeepJalRecRank.valid env s j ->
 StqFastTypeQBCpFlush.clean env s j -> StqFastTypeQBCpControl.local env s j.
Proof.
 induction j as [|j IH];intros L N V C.
 - split;[intros x X;lia|split;[intros x X;lia|exact C]].
 - pose proof (DutEdge.previous _ _ _ _ L) as P.
   assert (N0:StqFastTypeQPlain.no_atomic s j) by (intros x y M;apply N;lia).
   assert (C0:StqFastTypeQBCpFlush.clean env s j) by (intros x X;apply C;lia).
   pose proof (NpcDeepJalRecAll.prefix env s (S j) j ltac:(lia) V) as V0.
   pose proof (IH P N0 V0 C0) as Q.
   pose proof (StqFastTypeQBCpControl.reduce _ _ _ _ P N0 Q) as B.
   assert (A:StqFastTypeQBCpControl.direct env s (S j)).
   { intros x X F a b G. destruct (Nat.eq_dec x j) as [->|D].
     - exact (NpcDeepJalRecDirect.direct _ _ _ _ _ _ P N0 B V0 F G).
     - exact (proj1 Q x ltac:(lia) F a b G). }
   split;[exact A|]. split;[|exact C].
   intros x X F a b G r R E.
   destruct (Nat.eq_dec x j) as [->|D];[|exact (proj1 (proj2 Q) x ltac:(lia) F a b G r R E)].
   exact (StqFastTypeQBReleasePath.quiet _ _ _ _ _ _ _ P N0 B F G (A j X F a b G) R).
Qed.
Theorem history init env s j : DutTrace.legal init env s j ->
 StqFastTypeQPlain.no_atomic s j -> NpcDeepJalRecRank.valid env s j ->
 StqFastTypeQBCpFlush.clean env s j -> protocol env s j.
Proof.
 intros L N V C. pose proof (reduce init env s j L N V C) as Q.
 destruct (NpcDeepTagUnited.shared _ _ _ _ L N (StqFastTypeQBCpControl.reduce _ _ _ _ L N Q)) as [D [_ W]].
 exact (conj D W).
Qed.
End NpcDeepJalRecRelease.
