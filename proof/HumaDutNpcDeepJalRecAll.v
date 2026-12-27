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
Module NpcDeepJalRecAll.
Lemma prefix env s j k:(k<=j)%nat -> NpcDeepJalRecRank.valid env s j -> NpcDeepJalRecRank.valid env s k.
Proof. intros J V t m a h q T;apply V;lia. Qed.
Lemma restart init env s j:
 DutTrace.legal init env s (S j) -> protocol env s (S j) ->
 NpcDeepJalRecRank.valid env s j -> initialized env s j ->
 running env s j=false -> ok (cycle s (S j)).
Proof.
 intros L C V B D. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 destruct (RobCapacity.reset_value _ _ _ _ P) as [b R].
 pose proof (RobOccupancy.on_trace _ _ _ _ b L R) as X.
 pose proof (NpcDeepJalIbAgeCounter.update _ _ _ _ L) as Y.
 assert (A:powered (env j)=b).
 { destruct R as [_ R]. change (sfind 2 (env j)=value 1 (Z.b2z b)) in R.
   unfold powered,flag,word. rewrite R. destruct b;reflexivity. }
 rewrite A in Y. unfold RobOccupancy.update in X. unfold NpcDeepJalIbAgeCounter.next in Y.
 assert (Z:Done.count (fst(s(S j)))=0 -> ftqcount (fst(s(S j)))=0 -> ok (cycle s (S j))).
 { intros X0 Y0. unfold ok,existing,cycle. rewrite X0,Y0. change (0<=0<=64). lia. }
 destruct b;[|apply Z;assumption].
 destruct (flag (fst (s j)) 89879) eqn:F;[apply Z;assumption|].
 destruct (flag (fst (s j)) 236994) eqn:M.
 - exact (NpcDeepJalRecCut.recover _ _ _ _ L C V B (conj A F) M).
 - unfold running,cycle in D. rewrite A,(NpcDeepJalIbAgeLaunch.normal d _ H (conj F M)) in D. discriminate.
Qed.
Theorem maintained init env s j:
 DutTrace.legal init env s j -> protocol env s j ->
 NpcDeepJalRecRank.valid env s j -> initialized env s j.
Proof.
 induction j as [|j IH];intros L C V b T U.
 - destruct U as (u&E&_);lia.
 - pose proof (prefix env s (S j) j ltac:(lia) V) as V0.
   pose proof (IH (DutEdge.previous _ _ _ _ L)
     (NpcDeepJalRecSource.prefix env s (S j) j ltac:(lia) C) V0) as P.
   destruct (Nat.eq_dec b (S j)) as [->|N];[|apply P;auto;lia].
   destruct U as (u&E&D). injection E as <-. exact (restart _ _ _ _ L C V0 P D).
Qed.
Theorem bounded init env s j:
 DutTrace.legal init env s (S j) -> protocol env s (S j) ->
 NpcDeepJalRecRank.valid env s (S j) -> ok (cycle s (S j)).
Proof.
 intros L C V. destruct (latest _ _ _ _ L) as (b&B&X).
 exact (proj1 (account _ _ _ _ _ (S j) L V B
  (maintained _ _ _ _ L C V b (proj1 X) B) X (Nat.le_refl _))).
Qed.
Theorem stable init env s k n t m:
 DutTrace.legal init env s k -> protocol env s k ->
 NpcDeepJalRecRank.valid env s k -> WbRobGeneration.origin env s k n t m ->
 NpcDeepJalRecControl.stable env s k t m.
Proof.
 intros L C V O a h i A I v X Z. right;right.
 pose proof (proj1 (proj1 O)) as T.
 exact (funded init env s k t m a h i L V (maintained _ _ _ _ L C V)
   T (NpcDeepJalIbAgeGeneration.running _ _ _ _ _ (proj1 O) (S t) ltac:(lia)) (proj1 (proj2 O)) A I).
Qed.
End NpcDeepJalRecAll.
