From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutPc HumaDutLdEnable HumaDutLdTrace
  HumaDutSlotsBank2 HumaDutCapture2 HumaDutStqTrace HumaDutStqProtocol
  HumaDutStqCommit HumaStore HumaDutReadRoute.
Import LoadLogic.
From Huma Require Import HumaDutWalkPorts HumaDutNpcRob.
From Huma Require Import HumaDutNpc HumaDutNpcCert HumaDutNpcTrace
 HumaDutMemoryValid HumaDutReclaim HumaDutSlotsBank0 HumaDutCapture0 HumaDutContNextPrefix.
Import MemoryValid.
From Huma Require Import HumaDutContNextGate.
Import ContGate.
From Huma Require Import HumaDutContNextSame HumaDutMatchSource HumaDutMatchFront
 HumaDutMatchFtqRead HumaDutPclenShared HumaDutMatchDiagJoint HumaDutMatchDiagVa
 HumaDutMatchDiagField HumaDutMatchDiagTrace HumaDutMatchDiagAll HumaDutStq HumaDutEnvironment.
From Huma Require Import HumaDutPipelineExtend HumaDutPipelineLanes
 HumaDutStqFastTypeQNoA HumaDutContAdjacent HumaDutFrontRetired HumaDutFrontPacket
 HumaDutFrontOrigin HumaDutFrontSweep HumaDutMatchFtqEdge HumaDutMatchDiag.
From Huma Require Import HumaDutPipelineAdjacent HumaDutPipelineAdjacentControl
 HumaDutPipelineAdjacentPredict HumaDutNpcDeepRecord HumaDutNpcNextOrigin HumaDutNpcNextBru
 HumaDutRobDoneGrant HumaDutWbRobRetained.
From Huma Require Import HumaDutPipelineAdjacentResolution HumaDutPipelineAdjacentSpan
 HumaDutPipelineAdjacentCursor.
From Huma Require Import HumaDutPipelineAdjacentPacket HumaDutPipelineAdjacentRedirect
 HumaDutPipelineAdjacentRob HumaDutPipelineAdjacentOrigin HumaDutWbRobGeneration
 HumaDutRobDoneBase HumaDutRobDoneHistory HumaDutRobDoneOffers HumaDutRobDonePhysical HumaDutRobDoneSpan HumaDutRobDone
 HumaDutStqFastTypeQRing HumaDutStqFastTypeQRAge HumaDutStqFastTypeQRRepair HumaDutStqFastTypeQBBirth
 HumaDutSharedIssue HumaDutWbRobEnqueue HumaDutRobDoneCapacity HumaDutRobDoneOccupancy
 HumaDutRobDoneRecovery HumaDutRobDonePacket HumaDutStqFastTypeQBPaidResident HumaDutStqFastTypeQBOrder
 HumaDutRobDoneExecute HumaDutMatchRobPath HumaDutNpcNextPort HumaDutNpcNextPacket.
From Huma Require Import HumaDutNpcDeepTagClaim HumaDutNpcDeepJointRedirect
 HumaDutNpcDeepJointAll HumaDutRobDoneIssue HumaDutRobDoneIssueData HumaDutRobDoneProgress
 HumaDutWbRobLatest HumaDutWbRobEdge HumaDutWbRobOwned HumaDutRobDoneEnqueue.
From Huma Require Import HumaDutPipelineAdjacentMiss HumaDutPipelineAdjacentCandidate
 HumaDutPipelineAdjacentEpoch HumaDutPipelineAdjacentAge HumaDutRobDoneAge
 HumaDutRobDoneWinner.
From Huma Require Import HumaDutNpcDeepJalRecRoute HumaDutNpcDeepJointKind
 HumaDutNpcDeepJalIbAgeGeneration HumaDutNpcDeepJalIbAgeNext HumaDutNpcDeepJalIbAgeLaunch
 HumaDutSqNextReplay HumaDutNpcNextDispatch HumaDutNpcDeepLifeGiven.
Module PipelineAdjacentCleared.
Section Cycle.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j i t m x:nat).
Let st:=fst(s j).
Let n:=RobPhysical.index st i.
Hypothesis L:DutTrace.legal init env s j.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis I:(i<7)%nat.
Hypothesis R:rst st=true.
Hypothesis A:active st (S i)=true.
Hypothesis B:WbRobGeneration.origin env s j n t m.
Hypothesis X:(S t<x<j)%nat.
Hypothesis F:NpcDeepJalIbAgeNext.clear (fst(s x))=true.
Hypothesis Q:StqFastTypeQBBirth.slot (fst(s x))=n.
Lemma recovery :flag (fst(s x)) 236994=true.
Proof.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ x L ltac:(lia))) as [d H].
 destruct (flag _ _) eqn:D;[reflexivity|].
 pose proof (proj1 (proj2 (proj1 (proj2 (proj1 B)) x ltac:(lia)))) as V.
 rewrite (NpcDeepJalIbAgeLaunch.normal _ _ H (conj V D)) in F. discriminate.
Qed.
Lemma dispatch :NpcDeepLifeGiven.branch (fst(s(S t))) m.
Proof.
 pose proof (WbRobRetained.prefix _ _ _ _ x L ltac:(lia)) as P.
 pose proof (proj2 (SharedIssue.derive _ _ _ _ P
   (FrontRetired.history _ _ _ _ P ltac:(intros q b U;apply N;lia)))) as D.
 apply (proj2 (NpcDeepJalRecRoute.assigned _ _ _ _ (S t) m P D recovery
   ltac:(rewrite Q;exact (PipelineAdjacentMiss.earlier _ _ _ _ _ _ x B ltac:(lia))))).
Qed.
Theorem control:Npc.ctl st i=true.
Proof.
 pose proof (proj1 (PipelineAdjacent.prior _ _ _ _ L i I A)) as V.
 destruct (PipelineExtend.extend _ _ _ _ i L N ltac:(lia) R V) as (e&u&K&M&E&_&D).
 pose proof (proj1 (SqNextReplay.event _ _ _ _ i K E)) as Y.
 unfold SqNextReplay.selected in Y.
 rewrite (proj1 (D j (le_n j))) in Y.
 pose proof (proj1 (proj2 (WbRobGeneration.held _ _ _ _ _ _ B))) as T.
 change (Npc.ty st i = fst (SqNextReplay.replay u j (n mod 8) (n/8))) in Y.
 rewrite (SqNextReplay.history _ _ _ _ (n mod 8) (n/8) (DutEdge.previous _ _ _ _ K)
    ltac:(apply Nat.mod_upper_bound;lia) ltac:(apply Nat.div_lt_upper_bound;[lia|exact T])),
    (proj1 (D j (le_n j))) in Y.
 change (Npc.ty st i = NpcNextDispatch.ty st n) in Y.
 pose proof (NpcDeepJointKind.retained init env s (S t) j n m L ltac:(lia) T (proj2 B)
  dispatch (NpcDeepJalIbAgeGeneration.running _ _ _ _ _ (proj1 B)) (proj2 (proj2 (proj1 B)))) as Br.
 unfold Npc.ctl. rewrite Y. fold st in Br.
 destruct Br as [-> | [-> | ->]];reflexivity.
Qed.
End Cycle.
End PipelineAdjacentCleared.
