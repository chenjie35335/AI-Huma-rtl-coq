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

Module NpcDeepJalRecDirect.
Import NpcDeepJalPath.
Lemma correct init env s k n t m: DutTrace.legal init env s k ->
 protocol env s k -> NpcDeepJalRecRank.valid env s k -> WbRobGeneration.origin env s k n t m ->
 GprOriginMatch.insn (packet s t m) mod 128=111 ->
 NpcDeepJalFront.correct (fst(s k)) (packet s t m).
Proof.
 intros L C V O J.
 pose proof (NpcDeepJalRecAll.stable init env s k n t m L C V O) as H.
 pose proof (NpcDeepJalRecControl.origin _ _ _ _ _ _ _ L C O H) as B.
 pose proof (proj1 (proj1 O)) as T. pose proof (proj1 (proj2 O)) as E.
 pose proof (NpcDeepJalIbAgeGeneration.running _ _ _ _ _ (proj1 O)) as W.
 pose proof (NpcDeepJalIbAgeBound.protect _ _ _ _ t m L ltac:(lia) E W B) as Y.
 pose proof (NpcDeepJalIbAgeRestart.protect _ _ _ _ t m L ltac:(lia) E W Y) as F.
 pose proof (NpcDeepJalIbAgeCover.protect _ _ _ _ t m L ltac:(lia) E W F) as A.
 pose proof (NpcDeepJalIbAgeOrigin.allocation init env s k t m L ltac:(lia) E J A) as Q.
 destruct (NpcDeepJalIqControl.reduce init env s k (packet s t m) L J Q) as (u&D&R).
 apply (NpcDeepJalWriteControl.recover init env s k _ L).
 apply (NpcDeepJalFifoControl.aligned_write init env s k _ L). exists u. split;[exact D|].
 pose proof (MatchSource.earlier _ _ _ _ _ D) as G.
 destruct (Stq.on_trace _ _ _ _ (WbRobRetained.prefix _ _ _ _ u L ltac:(lia))) as [d [X U]].
 exact (NpcDeepJalPdVote.corrected d _ (MatchExtract.cut (packet s t m) 115 3) _ X U (bitSlice_bounds 115 118 (packet s t m)) R).
Qed.
Import NpcDeepJalDirect StqFastTypeQBBirth.
Theorem direct init env s j a b :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 StqFastTypeQBUnited.pending env s j -> NpcDeepJalRecRank.valid env s j ->
 flag (fst(s j)) 236994=true -> branch env s j (slot (fst(s j))) a b ->
 StqFastTypeQBPositive.ty (fst(s a)) b<>1.
Proof.
 intros L N B Y F G Ty.
 destruct (NpcDeepTagUnited.shared _ _ _ _ L N B) as (D&A&W&R).
 pose proof (proj1 (proj1 G)) as Bound.
 destruct j as [|j];[lia|].
 destruct (NpcDeepTagEdge.recover _ _ _ _ L F) as (P&V&T&K).
 destruct j as [|k].
 { destruct L as (q & ins & outs & rows & _ & _ & _ & _ & _ & Z & _).
   discriminate (Retire.unique _ _ _ _ _ P Z). }
 assert (X:forall l, RobExecute.candidate (fst(s(S k))) l=true ->
   RobPacket.target (fst(s(S k)))=word (fst(s(S k))) (RobIssue.feedback l) -> False).
 { intros l C Z.
   destruct (NpcDeepJalDirect.origin init env s k a b l (slot (fst(s(S(S k))))) L
     ltac:(intros p Q0;apply W;lia) ltac:(intros p Q0;apply R;lia) P C
     ltac:(unfold slot;rewrite T,Z;reflexivity) G) as (t&Eq&Path).
   subst a. pose proof (DutEdge.previous _ _ _ _ L) as L0. pose proof (proj1 (proj2 G)) as I.
   destruct (NpcDeepJalFront.issue _ _ _ _ _ _ _ L0 C I Path Ty) as [O Q].
   destruct Path as (i&H0&_). pose proof (proj1 H0) as U.
   apply Q. refine (correct init env s k (slot (fst(s(S(S k))))) t b
      (DutEdge.previous _ _ _ _ L0) _
      (NpcDeepJalRecAll.prefix env s (S(S k)) k ltac:(lia) Y) _ O).
   - exact (NpcDeepJalRecSource.prefix env s (S(S k)) k ltac:(lia) (conj D (conj W R))).
   - exact (origin_prefix env s (S(S k)) _ t b k G ltac:(lia)). }
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (RobPacket.chosen _ _ H V) as [[C Z]|[C Z]].
 - exact (X false C Z).
 - exact (X true C Z).
Qed.

End NpcDeepJalRecDirect.
