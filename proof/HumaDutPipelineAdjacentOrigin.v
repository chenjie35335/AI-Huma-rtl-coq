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
From Huma Require Import HumaDutWalkNextBareTrace HumaDutWalkNextBareGroup HumaDutMatchSource HumaDutMatchDiagField
 HumaDutWalkNextBarePhase HumaDutNpcDeepJalIqNop HumaDutMatchDiagLive HumaDutMatchFront
 HumaDutIqWordTrace HumaDutNpcDeepJalIqOrigin HumaDutWalkNextIqOrigin.
From Huma Require Import HumaDutIqWordGroup HumaDutNpcDeepJalIqFirst
 HumaDutNpcDeepJalIqHeld HumaDutNpcDeepJalIqAbsent HumaDutNpcDeepJalIqGroup
 HumaDutNpcDeepJalIqTrace HumaDutNpcDeepJalIqCode HumaDutNpcDeepJalIqInstr
 HumaDutWbRobRetained HumaDutFrontPacket HumaDutMatchDiagTrace.
From Huma Require Import HumaDutFrontLane HumaDutMatchRobPath HumaDutMatchReplay HumaDutMatchDecodeBus
 HumaDutMatchFtqRead HumaDutMatchFtqOrigin HumaDutFrontSweep HumaDutNpcDeepJalIbOrigin
 HumaDutNpcDeepJalIbQueue HumaDutNpcDeepJalIbSelected HumaDutNpcDeepJalIbEntry
 HumaDutNpcDeepJalIbUnique HumaDutMatchFtqEdge.
From Huma Require Import HumaDutNpcDeepJalIbAgeCover HumaDutPipelineRetired HumaDutNpcDeepJalIbAgeOrigin HumaDutStqFastTypeQBPack.
From Huma Require Import HumaDutRobTagTrace HumaDutGprOriginMatch HumaDutGprOrigin.
From Huma Require Import HumaDutNpcDeepJalIbAgeBound HumaDutNpcDeepJalIbAgeRestart HumaDutMatchPipeEdge
 HumaDutRobDoneEnqueue HumaDutMatchDecodeBus.
From Huma Require Import HumaDutRobDoneHistory HumaDutMatchRead.
From Huma Require Import HumaDutSharedIssue HumaDutPriority HumaDutGprOriginLink
 HumaDutRobDonePhysical HumaDutRobDonePort HumaDutRobDoneCursor.
From Huma Require Import HumaDutSequential.
From Huma Require Import HumaDutNpcDeepJalIbAgeStock HumaDutNpcDeepJalIbAgeGeneration HumaDutWbRobGeneration.
From Huma Require Import HumaDutNpcDeepJalRecControl.
From Huma Require Import HumaDutPipelineLast HumaDutNpcDeepJalRecAll HumaDutNpcDeepJalRecRank.
From Huma Require Import HumaDutNpcDeepJalRecClean HumaDutStqFastTypeQBCpControl
 HumaDutStqFastTypeQNoA HumaDutStqFastTypeQBUnited HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutPipelineActive HumaDutPipelineValid HumaDutStqFastTypeQBOrigin HumaDutGprOriginCommit.
From Huma Require Import HumaDutFrontRetired HumaDutWbRobEnqueue HumaDutStqFastTypeQBDispatchOrder
 HumaDutStqFastTypeQBOrder HumaDutPipelineAdjacentRob HumaDutContNextGate HumaDutRobDoneTally
 HumaDutNpcDeepJalIbRank.
Module PipelineAdjacentOrigin.
Import MatchFront MatchPipeEdge FrontRetired.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Hypothesis P:DutTrace.legal init env s j.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Lemma from_slot i t m:(i<8)%nat ->
 WbRobGeneration.origin env s j (RobPhysical.index (cycle s j) i) t m ->
 route env s j i /\ exists a,rename_time env s (S t)=Some a /\ MatchRobPath.retired env s j i=Some(a,m).
Proof.
 intros I G. destruct j as [|v];[pose proof (proj1 (proj1 G));lia|]. destruct (WbRobGeneration.held _ _ _ _ _ _ G) as [J [B _]].
 pose proof (WbRobRetained.prefix _ _ _ _ (S t) P ltac:(lia)) as Lt.
 destruct (Frame.at_edge _ _ _ _ Lt) as [d H].
 assert (S0:RobHistory.sourced env s (S v) (RobPhysical.index (cycle s (S v)) i)).
 { exists (S t). split;[exact (proj1 G)|]. split.
   - exact (proj1 (WbRobEnqueue.selected _ _ _ _ H B (proj2 G))).
   - exists m. exact (proj2 G). }
 assert (Q:Z.to_nat (MatchRead.robid (cycle s (S v)) i)=RobPhysical.index (cycle s (S v)) i).
 { unfold cycle in B,S0 |- *. rewrite (GprOriginLink.row_id _ _ _ _ _ P I),
     (GprOriginCommit.occupied _ _ _ _ _ P B S0). exact (Nat2Z.id _). }
 destruct (StqFastTypeQBOrigin.dispatch _ _ _ _ _ Lt ltac:(lia) (proj1 (proj2 G))) as (a&X&_&_&_&_&_&V).
 rewrite <-Q in G.
 pose proof (PipelineActive.replay _ _ _ _ i _ _ _ P G X) as R.
 split;[|exists a;auto].
 pose proof (RobTagTrace.tags _ _ _ _ _ _ _ P I Q R) as T.
 pose proof (FrontRetired.recovered _ _ _ _ i P (history _ _ _ _ P N)) as U.
 pose proof (NpcDeepJalIbAgeGeneration.running _ _ _ _ _ (proj1 G) (S t) ltac:(lia)) as D.
 pose proof (NpcDeepJalIbAgeStock.reduce _ _ _ _ t m P ltac:(lia) (proj1 (proj2 G)) D (U a m t R G X)) as Z0.
 pose proof (NpcDeepJalIbAgeGeneration.intact _ _ _ _ _ _ _ P G Z0) as A.
 destruct (NpcDeepJalIbAgeOrigin.available _ _ _ t m a Lt (proj1 (proj2 G)) X) as (h&q&O&[B0 _]&_).
 exists a,m,h,q. exact (conj R (conj (conj (or_intror V) T) (conj O (conj B0 (A a h q X O))))).
Qed.
Theorem pair i:(i<7)%nat -> ContGate.rst (cycle s j)=true -> ContGate.active (cycle s j) (S i)=true ->
 route env s j i /\ route env s j (S i) /\
 exists a m b n,MatchRobPath.retired env s j i=Some(a,m) /\
 MatchRobPath.retired env s j (S i)=Some(b,n) /\ StqFastTypeQBOrder.younger a m b n.
Proof.
 intros I R A. destruct (PipelineAdjacentRob.pair _ _ _ _ i P N ltac:(lia) R A) as (t&m&u&n&F&G&O).
 destruct (from_slot i _ _ ltac:(lia) F) as [X (a&V&D)].
 destruct (from_slot (S i) _ _ ltac:(lia) G) as [Y (b&W&E)].
 split;[exact X|]. split;[exact Y|]. exists a,m,b,n. split;[exact D|]. split;[exact E|].
 pose proof (proj1 (proj1 F)). pose proof (proj1 (proj1 G)).
 apply (proj1 (StqFastTypeQBDispatchOrder.ordered _ _ _ _ _ _ _ _ _ _ P ltac:(eapply Nat.lt_le_incl;eapply (proj1 (proj1 F)))
   ltac:(eapply Nat.lt_le_incl;eapply (proj1 (proj1 G))) (proj1 (proj2 F)) (proj1 (proj2 G)) V W)).
 unfold StqFastTypeQBOrder.younger,PipelineAdjacentRob.relation in *. lia.
Qed.
End Trace.
End PipelineAdjacentOrigin.
