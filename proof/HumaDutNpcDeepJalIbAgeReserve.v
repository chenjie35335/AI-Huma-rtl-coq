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
Module NpcDeepJalIbAgeReserve.
Import NpcDeepJalIbAgePrefix.
Definition credit s h j x:=0<=x<Done.count (cycle s j) /\ ends (cycle s j) x<=older s h j.
Lemma step init env s j h x:
 DutTrace.legal init env s (S j) -> NpcDeepLifeWindow.running env s j ->
 credit s h j x ->
 (if flag (cycle s j) 57664 then x<=RobRecover.offset (cycle s j) else RobOccupancy.used (cycle s j)<=x) ->
 credit s h (S j) (x-RobOccupancy.used (cycle s j)).
Proof.
 intros L R [[P A] B] D.
 destruct (NpcDeepLifeWindow.next _ _ _ _ L R) as (V&Q&M&C).
 set (st:=cycle s j) in *. set (nxt:=cycle s (S j)) in *.
 change (fst (s j)) with st in V,Q,M,C. change (fst (s (S j))) with nxt in C.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 unfold RobCapacity.bounded in Q.
 assert (U:RobOccupancy.used st<=x).
 { destruct (flag st 57664) eqn:F;[pose proof (RobRecover.suspended d st H F);lia|assumption]. }
 assert (E:flag st 57664=true -> x<=RobRecover.offset st).
 { destruct (flag st 57664);[auto|discriminate]. }
 pose proof (NpcDeepJalIbAgeShift.shift _ _ _ _ x L R (conj U (Z.lt_le_incl _ _ A)) E) as T.
 fold st nxt in T. unfold credit. fold nxt. split.
 - destruct (flag st 57664);lia.
 - rewrite older_tick. fold st. unfold debit.
   pose proof (RobTally.range (accepted st) 8) as W. fold (pop st) in W.
   destruct (flag st 236994);lia.
Qed.
Theorem kept init env s h p j x n:
 DutTrace.legal init env s j -> (p<=j)%nat ->
 (forall q,(p<=q<j)%nat -> NpcDeepLifeWindow.running env s q) ->
 (forall q,(p<=q<j)%nat -> NpcDeepLifeWindow.holds (cycle s q) n) ->
 RobProgress.address (cycle s p) x=Z.of_nat n -> credit s h p x ->
 exists y, RobProgress.address (cycle s j) y=Z.of_nat n /\ credit s h j y.
Proof.
 induction j as [|j IH];intros L T W U A C.
 - assert (p=O) by lia. subst;exists x;auto.
 - destruct (Nat.eq_dec p (S j)) as [->|B];[exists x;auto|].
   destruct (IH (DutEdge.previous _ _ _ _ L) ltac:(lia) ltac:(intros;apply W;lia) ltac:(intros;apply U;lia) A C) as (y&D&E).
   specialize (W j ltac:(lia)). specialize (U j ltac:(lia) y (proj1 E) D).
   exists (y-RobOccupancy.used (cycle s j)). split;[|exact (step _ _ _ _ _ _ L W E U)].
   destruct (NpcDeepLifeWindow.next _ _ _ _ L W) as (_&_&M&_).
   change (fst (s j)) with (cycle s j) in M. change (fst (s (S j))) with (cycle s (S j)) in M.
   rewrite (RobOrigin.move _ _ _ M).
   replace (RobOccupancy.used (cycle s j)+(y-RobOccupancy.used (cycle s j))) with y by lia. exact D.
Qed.
Definition distance st m:=Done.count st-RobOccupancy.used st+RobEnqueue.rank st m.
Definition row st m:=Z.to_nat (RobDispatch.index st m).
Lemma enter init env s j m:
 DutTrace.legal init env s (S j) -> NpcDeepLifeWindow.running env s j ->
 RobEnqueue.active (cycle s j) m ->
 let st:=cycle s j in let x:=distance st m in
 RobProgress.address (cycle s (S j)) x=Z.of_nat (row st m) /\ 0<=x<Done.count (cycle s (S j)).
Proof.
 intros L R E st x. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (RobEnqueue.position d st H _ E) as [P J].
 destruct (NpcDeepLifeWindow.next _ _ _ _ L R) as (_&Q&M&C).
 change (fst (s j)) with st in M,C,Q. change (fst (s (S j))) with (cycle s (S j)) in M,C.
 unfold x,distance,row. rewrite (RobOrigin.move _ _ _ M),J.
 unfold RobEnqueue.target. rewrite Z2Nat.id by (apply Z.mod_pos_bound;lia).
 split;[f_equal;lia|]. unfold RobCapacity.bounded in Q.
 destruct (flag st 57664) eqn:F;[pose proof (RobRoom.recovered d st H F)|];lia.
Qed.
End NpcDeepJalIbAgeReserve.
