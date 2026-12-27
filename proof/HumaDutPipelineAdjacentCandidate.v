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
From Huma Require Import HumaDutPipelineAdjacentPacket
 HumaDutPipelineAdjacentRob HumaDutPipelineAdjacentOrigin HumaDutWbRobGeneration
 HumaDutRobDoneBase HumaDutRobDoneHistory HumaDutRobDoneOffers HumaDutRobDonePhysical HumaDutRobDoneSpan HumaDutRobDone
 HumaDutStqFastTypeQRing HumaDutStqFastTypeQRAge HumaDutStqFastTypeQRRepair HumaDutStqFastTypeQBBirth
 HumaDutSharedIssue HumaDutWbRobEnqueue HumaDutRobDoneCapacity HumaDutRobDoneOccupancy
 HumaDutRobDoneRecovery HumaDutRobDonePacket HumaDutStqFastTypeQBPaidResident HumaDutStqFastTypeQBOrder
 HumaDutRobDoneExecute HumaDutMatchRobPath HumaDutNpcNextPort HumaDutNpcNextPacket.
From Huma Require Import HumaDutNpcDeepTagClaim HumaDutNpcDeepJointRedirect
 HumaDutNpcDeepJointAll HumaDutRobDoneIssue HumaDutRobDoneIssueData HumaDutRobDoneProgress
 HumaDutWbRobLatest HumaDutWbRobEdge HumaDutWbRobOwned HumaDutRobDoneEnqueue.
Module PipelineAdjacentCandidate.
Import WbRobRetained.
Theorem owner init env s k l :
 DutTrace.legal init env s (S k) -> StqFastTypeQNoA.rv32im s (S k) ->
 DutTrace.signal (env (S k)) reset_n_id 1 1 ->
 let st:=fst(s(S k)) in RobExecute.candidate st l=true ->
 let n:=Z.to_nat (word st (RobIssue.feedback l)) in
 exists t m,WbRobGeneration.origin env s (S k) n t m /\ NpcDeepTagClaim.claim s k l n t m.
Proof.
 intros L N R st C n.
 destruct (SharedIssue.derive _ _ _ _ L (FrontRetired.history _ _ _ _ L N)) as [D [W G]].
 assert (Y:NpcDeepJointAll.recovery s k) by (intros p P;apply G;lia).
 destruct (RobIssue.provenance _ _ _ _ l L C) as [K [I X]].
 unfold n,st. rewrite X.
 destruct (NpcDeepTagClaim.issue _ _ _ _ l L ltac:(intros p P;apply W;lia) Y
   (NpcDeepJointRedirect.active _ _ K) I) as (t&m&B).
 pose proof (NpcDeepTagClaim.live _ _ _ _ l L ltac:(intros p P;apply W;lia) Y R C) as Live.
 set (r:=Z.to_nat (RobIssueData.source (fst(s k)) l)) in *.
 assert (U:(r<128)%nat).
 { destruct Live as (x&_&E). unfold RobProgress.address in E.
   pose proof (Z.mod_pos_bound (HumaDutRobDoneCursor.RobCursor.head st+x) 128 ltac:(lia)). unfold st in *. lia. }
 destruct (WbRobGeneration.source _ _ _ _ _ L (RobHistory.resident_source _ _ _ _ _ L ltac:(lia) D
   (conj U Live))) as (u&v&[[T [H Z]] A]).
 destruct B as [Targets [Br [Path Q]]].
 assert (P:(S(S t)<=k)%nat) by (destruct Path as (i&[J _]&_);exact J).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [d Ob].
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S u) L ltac:(lia))) as [d0 Ob0].
 pose proof (proj1 (WbRobEnqueue.selected _ _ _ _ Ob U Targets)) as Alloc.
 pose proof (proj1 (WbRobEnqueue.selected _ _ _ _ Ob0 U A)) as Alloc0.
 assert (J:t=u). { apply (WbRobLatest.unique s (S k) r t u);split;[lia|exact (conj Alloc Q)|lia|exact (conj Alloc0 Z)]. }
 subst u. exists t,m. exact (conj (conj (conj T (conj H Z)) Targets)
    (conj Targets (conj Br (conj Path Q)))).
Qed.
End PipelineAdjacentCandidate.
