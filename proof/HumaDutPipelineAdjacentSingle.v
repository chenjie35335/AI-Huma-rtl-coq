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
Module PipelineAdjacentSingle.
Import WbRobRetained NpcDeepEpochEarlier NpcDeepPickAssignment.
Lemma distinct d st i:observed d st -> (i<32)%nat ->
 pick st 1 (NpcDeepIqLayout.take O i)=1 ->
 pick st 1 (NpcDeepIqLayout.take 1 i)=1 -> False.
Proof.
 intros H I X Y. apply Z.eqb_eq in X,Y.
 change ((bitSlice (word st 32486) (Z.of_nat i) (Z.of_nat i+1)=?1)=true) in X.
 change ((bitSlice (word st (ReadZero.id (PipelineBruBusySelect.out 1))) (Z.of_nat i) (Z.of_nat i+1)=?1)=true) in Y.
 rewrite Reclaim.extract in X,Y by lia.
 rewrite (PipelineBruBusySelect.data _ _ 1 H ltac:(lia)),Z.land_spec in Y.
 apply andb_true_iff in Y as [Y _].
 destruct (PipelineBruBusySelect.row_mask 1 ltac:(lia)) as [P V].
 pose proof (ExLoadBits.drive d st H _ 32 _ _ ltac:(lia) V
  (ExLoadBits.conjunction d st 32 _ _ _ _
    (ExLoadBits.from_good d st 32 (node 32524) _ (PhysicalPc.get _ _ H 32524 32 121 201 ltac:(vm_compute;auto)))
    (ExLoadBits.from_good d st 32 (ReadZero.op (PipelineBruBusySelect.mask 1)) _
      (PhysicalPc.get _ _ H _ _ _ _ P))) (Z.of_nat i) ltac:(lia)) as W.
 unfold ExLoadBits.test in W. rewrite W in Y. apply andb_true_iff in Y as [_ Y].
 change (Z.testbit (word st 32525) (Z.of_nat i)=true) in Y.
 assert (J:ReadZero.drives (ReadZero.L 32525 156 1013) 32 (ExLoadBits.invert (RV.resize 32 (node 32488))))
   by (vm_compute;reflexivity).
 pose proof (ExLoadBits.drive d st H _ 32 _ _ ltac:(lia) J
  (ExLoadBits.inverted d st _ _ _ (ExLoadBits.sized d st 32 _ _ ltac:(lia)
    (ExLoadBits.from_good d st 32 (node 32488) _ (PhysicalPc.get _ _ H 32488 32 152 12 ltac:(vm_compute;auto)))))
   (Z.of_nat i) ltac:(lia)) as T.
 change (Z.testbit (word st 32525) (Z.of_nat i)=negb (Z.testbit (word st 32488) (Z.of_nat i))) in T.
 rewrite T,negb_true_iff in Y.
 assert (D:ReadZero.drives (ReadZero.L 32488 152 12) 32 (ExLoadBits.either (RV.lit 32 0) (node 32486)))
   by (vm_compute;reflexivity).
 pose proof (ExLoadBits.drive d st H _ 32 _ _ ltac:(lia) D
   (ExLoadBits.disjunction d st 32 _ _ _ _
    (ExLoadBits.from_good d st 32 (RV.lit 32 0) 0 ltac:(split;[lia|reflexivity]))
    (ExLoadBits.from_good d st 32 (node 32486) _ (PhysicalPc.get _ _ H 32486 32 133 42 ltac:(vm_compute;auto))))
     (Z.of_nat i) ltac:(lia)) as U.
 change (Z.testbit (word st 32488) (Z.of_nat i)=
  (Z.testbit 0 (Z.of_nat i)||Z.testbit (word st 32486) (Z.of_nat i))) in U.
 rewrite U,X,orb_true_r in Y. exact (Bool.diff_true_false Y).
Qed.
Lemma one init env s n t m k l b:
 DutTrace.legal init env s k ->
 WbRobEnqueue.targets (fst(s(S t))) n m ->
 NpcDeepLifeGiven.branch (fst(s(S t))) m ->
 path s t m k l -> path s t m k b -> l=b.
Proof.
 intros L [V _] A (i&B&W&Y) (u&C&Z&X).
 pose proof (proj1 B) as T.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [d H].
 pose proof (NpcDeepPickCapacity.fits _ _ H _ V (NpcDeepEpochUnique.fire _ _ _ H (proj1 V) A)) as J.
 pose proof (NpcDeepEpochPut.unique _ _ _ _ _ H J (proj1 (proj2 B)) (proj1 (proj2 C)) W Z) as R.
 subst u. destruct (Frame.at_edge _ _ _ _ L) as [e G].
 destruct l,b;try reflexivity;exfalso;[exact (distinct _ _ _ G (proj1 (proj2 B)) X Y)|exact (distinct _ _ _ G (proj1 (proj2 B)) Y X)].
Qed.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j n t m:nat).
Hypothesis L:DutTrace.legal init env s j.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis B:WbRobGeneration.origin env s j n t m.
Lemma path_at k l:(S t<S k<j)%nat -> seen s n k l ->
 flag (fst(s k)) (RobExecute.issued l)=true /\ path s t m k l.
Proof.
 intros K H. pose proof (prefix _ _ _ _ (S k) L ltac:(lia)) as P.
 destruct (launch _ _ _ _ _ _ P H) as (_&Y&E&G).
 split;[exact E|].
 destruct (proj2 (SharedIssue.derive _ _ _ _ L (FrontRetired.history _ _ _ _ L N))) as [D R].
 pose proof (proj1 (NpcDeepJointLaunch.issued _ _ _ _ l P
   ltac:(intros a A;apply D;lia) ltac:(intros a A;apply R;lia) Y E)) as O.
 rewrite G,Nat2Z.id in O. destruct O as (u&v&V&Z).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) P ltac:(lia))) as [d H0].
 destruct (WbRobEnqueue.selected _ _ _ _ H0 (proj1 (proj2 (WbRobGeneration.held _ _ _ _ _ _ B)))
   (proj2 B)) as [X C].
 assert (W:NpcDeepPickUnique.allocated s (S k) n t m).
 { split;[|exact (proj1 (proj1 (proj2 B)))]. split;[|exact C].
   split;[lia|]. split;[exact X|]. intros a A. apply (proj2 (proj2 (proj1 B)));lia. }
 destruct (NpcDeepPickUnique.unique _ _ _ _ _ _ _ V W) as [-> ->]. exact Z.
Qed.
Theorem unique k l p b:
 NpcDeepLifeGiven.branch (fst(s(S t))) m ->
 (S t<S k<j)%nat -> seen s n k l -> (S t<S p<j)%nat -> seen s n p b -> k=p /\ l=b.
Proof.
 intros Br K X P Y. destruct (path_at _ _ K X) as [E G]. destruct (path_at _ _ P Y) as [F D].
 destruct (Nat.lt_trichotomy p k) as [Q|[Q|Q]].
 - exact (False_rect _ (NpcDeepEpochUnique.single _ _ _ _ _ _ _ _ _ _ (prefix _ _ _ _ k L ltac:(lia)) Q F (proj2 B) Br G D)).
 - subst p. split;[reflexivity|exact (one _ _ _ _ _ _ _ _ _ (prefix _ _ _ _ k L ltac:(lia)) (proj2 B) Br G D)].
 - exact (False_rect _ (NpcDeepEpochUnique.single _ _ _ _ _ _ _ _ _ _ (prefix _ _ _ _ p L ltac:(lia)) Q E (proj2 B) Br D G)).
Qed.
End Trace.
End PipelineAdjacentSingle.
