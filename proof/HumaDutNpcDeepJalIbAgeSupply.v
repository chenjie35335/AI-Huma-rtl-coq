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

Module NpcDeepJalIbAgeSupply.
Import NpcDeepJalIbAgePrefix NpcDeepJalIbAgeReserve NpcDeepJalIbAgeGuard.
Definition existing st:=ends st (Done.count st).
Definition appended s j r:=
 let st:=cycle s j in let nxt:=cycle s (S j) in
 RobTally.tally (fun i=>last nxt (Z.to_nat (Done.count st-RobOccupancy.used st)+i)%nat) (Z.to_nat r).
Fixpoint input_count s j:=match j with O=>0|S u=>
 input_count s u+appended s u (RobOccupancy.incoming (cycle s u)) end.
Definition enough s h t m:=
 existing (cycle s h)+(input_count s (S t)-input_count s h)
   +appended s (S t) (RobEnqueue.rank (cycle s (S t)) m)<=ftqcount (cycle s h).
Lemma sum init env s j r:
 DutTrace.legal init env s (S j) -> NpcDeepLifeWindow.running env s j ->
 let st:=cycle s j in
 flag st 57664=false -> 0<=r ->
 ends (cycle s (S j)) (Done.count st-RobOccupancy.used st+r)+pop st=
 existing st+appended s j r.
Proof.
 intros L R st F P.
 destruct (NpcDeepLifeWindow.next _ _ _ _ L R) as (_&B&_&_).
 change (fst (s j)) with st in B. unfold RobCapacity.bounded in B.
 assert (K:flag st 57664=true -> Done.count st<=RobRecover.offset st) by congruence.
 pose proof (NpcDeepJalIbAgeShift.shift _ _ _ _ (Done.count st) L R
    (conj (proj2 (proj1 B)) (Z.le_refl _)) K) as T.
 fold st in T. unfold existing. rewrite T. unfold ends,appended. cbv zeta. fold st.
 rewrite Z2Nat.inj_add,NpcDeepJalIbAgeShift.split_tally by lia. lia.
Qed.
Theorem plain init env s h j:DutTrace.legal init env s j -> (h<=j)%nat ->
 (forall x,(h<=x<j)%nat -> NpcDeepLifeWindow.running env s x /\ flag (cycle s x) 236994=false) ->
 existing (cycle s j)+(total debit s j-total debit s h)=
 existing (cycle s h)+(input_count s j-input_count s h).
Proof.
 induction j as [|j IH];intros L B W;[assert (h=O) by lia;subst;lia|].
 destruct (Nat.eq_dec h (S j)) as [->|Q];[lia|].
 destruct (W j ltac:(lia)) as [R F].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 pose proof (RobOccupancy.ordinary d (cycle s j) H F) as N.
 specialize (IH P ltac:(lia) ltac:(intros;apply W;lia)).
 destruct (NpcDeepLifeWindow.next _ _ _ _ L R) as (_&V&_&C).
 change (fst (s j)) with (cycle s j) in V,C. change (fst (s (S j))) with (cycle s (S j)) in C.
 rewrite N in C. unfold RobCapacity.bounded in V.
 pose proof (sum _ _ _ _ (RobOccupancy.incoming (cycle s j)) L R N ltac:(lia)) as T.
 rewrite <-C in T. fold (existing (cycle s (S j))) in T.
 cbn [total input_count]. unfold debit at 2. rewrite F. lia.
Qed.
Theorem reserve init env s h t m:DutTrace.legal init env s (S(S t)) ->
 RobEnqueue.active (cycle s (S t)) m ->
 NpcDeepLifeWindow.running env s (S t) ->
 (h<=S t)%nat ->
 (forall x,(h<=x<S t)%nat -> NpcDeepLifeWindow.running env s x /\ flag (cycle s x) 236994=false) ->
 enough s h t m -> reserved s h t m.
Proof.
 intros L E R T W A.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (plain init env s h (S t) P T W) as B.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 destruct (RobEnqueue.position d (cycle s (S t)) H _ E) as [U _].
 assert (N:flag (cycle s (S t)) 57664=false).
 { destruct (flag _ _) eqn:G;[pose proof (RobRoom.recovered d (cycle s (S t)) H G);lia|reflexivity]. }
 pose proof (sum _ _ _ _ (RobEnqueue.rank (cycle s (S t)) m) L R N ltac:(lia)) as X.
 assert (D:debit (cycle s (S t))<=pop (cycle s (S t))).
 { unfold debit,pop. pose proof (RobTally.range (accepted (cycle s (S t))) 8). destruct (flag (cycle s (S t)) 236994);lia. }
 unfold reserved,distance. rewrite older_tick. unfold older. unfold enough in A. lia.
Qed.
End NpcDeepJalIbAgeSupply.
