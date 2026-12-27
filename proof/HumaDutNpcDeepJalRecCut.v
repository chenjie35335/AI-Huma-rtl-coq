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
Module NpcDeepJalRecCut.
Lemma redirected init env s j x:
 DutTrace.legal init env s (S j) -> NpcDeepLifeWindow.running env s j ->
 let st:=cycle s j in
 flag st 57664=true -> 0<=x<Done.count st ->
 RobProgress.address st x=Z.of_nat (StqFastTypeQBBirth.slot st) ->
 existing (cycle s (S j))<=ends st x+1.
Proof.
 intros L R st G X A.
 destruct (NpcDeepLifeWindow.next _ _ _ _ L R) as (B&_&_&Y). change (fst (s j)) with st in B,Y.
 change (fst (s (S j))) with (cycle s (S j)) in Y. rewrite G in Y.
 pose proof (DutEdge.previous _ _ _ _ L) as P. destruct (Frame.at_edge _ _ _ _ P) as [d H].
 pose proof (RobRecover.suspended d st H G) as M.
 pose proof (proj1 (PhysicalPc.get d st H 236996 7 849 1024 ltac:(vm_compute;auto))) as V.
 fold (RobRecover.redirect st) in V. unfold RobCapacity.valid in B.
 unfold StqFastTypeQBBirth.slot in A. rewrite Z2Nat.id in A by lia.
 assert (D:RobRecover.offset st=x).
 { unfold RobRecover.offset. rewrite <-A. unfold RobProgress.address.
   rewrite Zminus_mod_idemp_l by lia.
   replace (RobCursor.head st+x-RobCursor.head st) with x by lia. apply Z.mod_small;lia. }
 rewrite D in Y.
 assert (K:flag st 57664=true -> x<=RobRecover.offset st) by lia.
 pose proof (NpcDeepJalIbAgeShift.shift init env s j x L R ltac:(fold st;lia) K) as T.
 fold st in T. rewrite M,Z.sub_0_r in T.
 pose proof (RobTally.range (NpcDeepJalIbAgeCommit.accepted st) 8) as Q.
 fold (NpcDeepJalIbAgeCommit.pop st) in Q.
 unfold existing. rewrite Y,T. unfold ends.
 replace (Z.to_nat (x+1)) with (S (Z.to_nat x)) by lia. cbn [RobTally.tally].
 destruct (last (cycle s (S j)) (Z.to_nat x));cbn [Z.b2z];lia.
Qed.
Theorem recover init env s j:
 DutTrace.legal init env s (S j) -> protocol env s (S j) ->
 NpcDeepJalRecRank.valid env s j -> initialized env s j ->
 NpcDeepLifeWindow.running env s j -> flag (cycle s j) 236994=true ->
 ok (cycle s (S j)).
Proof.
 intros L C V B R F.
 pose proof (DutEdge.previous _ _ _ _ L) as P. destruct (Frame.at_edge _ _ _ _ P) as [d H].
 set (st:=cycle s j) in *. set (n:=StqFastTypeQBBirth.slot st).
 pose proof (NpcDeepLifeWait.power _ _ _ _ P (proj1 R)) as Z.
 pose proof (StqFastTypeQRRepair.repair d st H F (proj2 R)) as D.
 pose proof (proj1 C j ltac:(lia) Z D) as In.
 pose proof (NpcDeepJalRecSource.prefix env s (S j) j ltac:(lia) C) as C0.
 pose proof (RobHistory.resident_source _ _ _ _ n P (StqFastTypeQREdge.positive _ _ _ _ P Z)
    (proj1 C0) (proj1 (StqFastTypeQBBirth.physical d st H In))) as Q.
 destruct (WbRobGeneration.source _ _ _ _ _ P Q) as (t&m&O).
 pose proof (proj1 (proj1 O)) as T. pose proof (proj1 (proj2 O)) as E.
 pose proof (WbRobRetained.prefix _ _ _ _ (S t) P ltac:(lia)) as Pt.
 destruct (StqFastTypeQBOrigin.dispatch _ _ _ _ _ Pt ltac:(lia) E) as (a&A&_).
 destruct (NpcDeepJalIbAgeOrigin.available _ _ _ _ _ _ Pt E A) as (h&i&I&_).
 destruct (NpcDeepJalRecFund.reserve init env s j t m a h i n P V B O A I) as (x&J&X&K).
 pose proof (redirected _ _ _ _ _ L R (proj1 D) X J) as Bound.
 fold st in K,Bound.
 assert (S0:source env s j h) by (exists n,t,m,a,i;auto).
 pose proof (covered _ _ _ _ _ P C0 S0) as U.
 pose proof (positive _ _ _ _ P C0 h U) as Y.
 destruct (Y j (conj (proj1 U) (Nat.le_refl j))) as [G Ht].
 destruct (NpcDeepJalRecRoute.assigned _ _ _ _ (S t) m P (proj2 C0) F O) as [Z0 Br].
 pose proof (eq_trans Z0 (NpcDeepJalRecFetch.address init env s t m a h i Pt E Br A I)) as D0.
 pose proof (restore _ _ _ Ht G D0) as M. fold st in M.
 assert (NN:0<=older s h j).
 { pose proof (RobTally.range (last st) (Z.to_nat x)) as Bx. unfold ends in K. lia. }
 destruct (NpcDeepJalIbAgeBound.retained init env s h j P (proj1 U) (proj1 (proj2 U))
  ltac:(intros u Q0;exact (proj1 (proj2 (proj2 U) u Q0))) NN
  ltac:(intros u Q0 _;exact (proj1 (Y (S u) ltac:(lia))))) as (_&_&W&Room&_).
 fold st in W,Room.
 pose proof (NpcDeepJalIbAgeCounter.update _ _ _ _ L) as FF.
 rewrite (proj1 R) in FF. unfold NpcDeepJalIbAgeCounter.next in FF. rewrite (proj2 R) in FF.
 change (fst (s j)) with st in FF. change (fst (s (S j))) with (cycle s (S j)) in FF.
 rewrite F in FF. unfold NpcDeepJalIbAgeSpace.recover in FF.
 assert (A0:0<=discard st) by (apply Z.mod_pos_bound;lia).
 rewrite Z.mod_small in FF by lia. unfold ok;lia.
Qed.
End NpcDeepJalRecCut.
