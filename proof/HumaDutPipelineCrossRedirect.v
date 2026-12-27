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
From Huma Require Import HumaDutNpcDeepEpochUnique HumaDutNpcDeepEpochEarlier
 HumaDutNpcDeepPickAssignment HumaDutNpcDeepEpochPut HumaDutNpcDeepPickCapacity
 HumaDutNpcDeepJointLaunch HumaDutNpcDeepPickUnique HumaDutNpcDeepIqHistory HumaDutNpcDeepIqLayout
 HumaDutPipelineBruBusySelect HumaDutReadZero HumaDutExLoadBits.
From Huma Require Import HumaDutWbBase HumaDutNpcDeepLifeWindow HumaDutPipelineAdjacentCleared HumaDutPipelineAdjacentRecoveredPc
 HumaDutPipelineAdjacentSingle HumaDutNpcDeepTagEdge.
From Huma Require Import HumaDutPipelineCrossControl HumaDutPipelineAdjacentFlow.
From Huma Require Import HumaDutPipelineAdjacentHit HumaDutPipelineCrossCorrection.
Module PipelineCrossRedirect.
Import PipelineAdjacentPredict PipelineAdjacentRedirect StqFastTypeQRing
 WbRobRetained StqFastTypeQRAge.
Section Cycle.

Variables (init:State) (env:nat->State) (s:nat->IFF) (j i t m x:nat).
Let st:=fst(s j).
Let n:=RobPhysical.index st i.
Hypothesis L:DutTrace.legal init env s j.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis I:(i<8)%nat.
Hypothesis R:rst st=true.
Hypothesis A:active st i=true.
Hypothesis Z0:word st 89879=0.
Hypothesis B:WbRobGeneration.origin env s j n t m.

Lemma recover : PipelineAdjacentFlow.redirect s j i=Some x ->
 (S t<x<j)%nat /\ NpcDeepJalIbAgeNext.clear (fst(s x))=true /\
 StqFastTypeQBBirth.slot (fst(s x))=n.
Proof.
 unfold PipelineAdjacentFlow.redirect. cbv zeta. fold st n.
 destruct (Npc.ctl st i);[|discriminate].
 destruct (NpcNextOrigin.origin s j n) as [[[|k] l]|] eqn:O;try discriminate.
 destruct (miss (fst(s(S k))) l) eqn:Miss;[|discriminate].
 intro E0. injection E0 as <-.
 pose proof (proj1 (proj1 B)) as T.
 destruct (NpcNextOrigin.source _ _ _ _ _ O) as (J&W&Hit&_).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [d0 H0].
 pose proof (proj1 (WbRobEnqueue.selected _ _ _ _ H0
   (proj1 (proj2 (WbRobGeneration.held _ _ _ _ _ _ B))) (proj2 B))) as Z.
 assert (K:(S t<S k)%nat).
 { destruct (Nat.lt_ge_cases (S t) (S k));[assumption|].
   specialize (W (S t) ltac:(lia)). congruence. }
 destruct (proj1 (proj2 (proj1 B)) (S k) ltac:(lia)) as (Power&Flush&Resident).

 pose proof (prefix _ _ _ _ (S(S k)) L ltac:(lia)) as E.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ E)) as [d H].
 unfold NpcNextPort.hit in Hit. apply andb_true_iff in Hit as [V G]. apply Z.eqb_eq in G.
 assert (C:RobExecute.candidate (fst(s(S k))) l=true) by (rewrite (PipelineAdjacentRedirect.valid _ _ l H);exact (proj2 (andb_true_iff _ _) (conj V Miss))).
 destruct (registered _ _ _ _ l E Power Flush C) as [M Tag].
 assert (J0:(S(S k)<j)%nat).
 { destruct (Nat.eq_dec (S(S k)) j) as [Eq|Eq];[|lia].
   destruct (PipelineExtend.extend _ _ _ _ i L N I R (proj1 (Z.eqb_eq _ _) A))
     as (e&v&L0&_&Evt&_&D).
   pose proof (proj1 (RobDone.event _ _ _ _ _ L0 Evt)) as B0.
   rewrite (proj1 (D j (le_n j))) in B0. rewrite Eq in M. congruence. }

 split;[lia|].
 destruct (Frame.at_edge _ _ _ _ E) as [g D].
 split.
 { pose proof (CsrIrq.lor _ _ D 108109 288 75 89879 236994 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ D 89879 287 110 ltac:(vm_compute;auto)) (tap_bit _ _ D 236994 849 1022 ltac:(vm_compute;auto))) as Y.
   unfold NpcDeepJalIbAgeNext.clear. rewrite (ReadRoute.bit_value _ _ _ _ Y),M,orb_true_r. reflexivity. }
 destruct (proj1 (proj2 (proj1 B)) (S(S k)) ltac:(lia)) as (Reset&Clear&Live0).
 pose proof (StqFastTypeQRRepair.repair _ _ D M Clear) as Repair.
 pose proof (SharedIssue.redirects _ _ _ _ L (or_intror (FrontRetired.history _ _ _ _ L N))
    (S(S k)) J0 Reset Repair) as Window.
 destruct (StqFastTypeQBBirth.physical _ _ D Window) as [Live [Offset _]].
 pose proof (PipelineAdjacentMiss.bounded _ _ _ _ _ (prefix _ _ _ _ (S(S(S k))) L ltac:(lia)) Reset Repair Live0) as Max.
 pose proof (proj1 (proj2 (advance _ _ _ _ _ E Power Flush Resident))) as Move.
 pose proof (proj1 (proj2 (advance _ _ _ _ _ E Power Flush Live))) as Shift.
 assert (Min:age (fst(s(S(S k)))) (StqFastTypeQBBirth.slot (fst(s(S(S k)))))<=age (fst(s(S(S k)))) n).
 { apply Z.nlt_ge. intro Smaller.
   apply (PipelineAdjacentHit.ordered _ _ _ _ l (DutEdge.previous _ _ _ _ E)
      ltac:(intros p z P;apply N;lia) Power).
   apply (defeat _ _ _ H C).
   pose proof (eq_trans (f_equal Z.to_nat G) (Nat2Z.id _)) as Eq.
   change (PipelineAdjacentRedirect.index (fst(s(S k))) l=n) in Eq. rewrite Eq,<-Tag.
   fold (StqFastTypeQBBirth.slot (fst(s(S(S k))))). lia. }
 pose proof (proj1 (RobCapacity.on_trace _ _ _ _ E)) as Good.
 exact (eq_trans (eq_sym (proj2 (place _ _ Good Live)))
     (eq_trans (f_equal (idx _) (Z.le_antisymm _ _ Min ltac:(lia))) (proj2 (place _ _ Good Resident)))).
Qed.
Theorem redirect : PipelineAdjacentFlow.redirect s j i=Some x ->
 Npc.ctl st i=true /\ word (fst(s x)) 158389=Npc.target st i.
Proof.
 intro V. destruct (recover V) as [X [F Q]].
 destruct (PipelineCrossCorrection.redirect _ _ _ _ _ _ _ _ L N I R A Z0 B X F Q) as [C [_ Y]].
 exact (conj C Y).
Qed.
End Cycle.
End PipelineCrossRedirect.
