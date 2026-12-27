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
From Huma Require Import HumaDutPipelineCrossRedirect HumaDutPipelineCrossRob HumaDutPipelineCrossPacket
 HumaDutStqFastTypeQBTime HumaDutContLast HumaDutMatchFtqOrigin HumaDutStqFastTypeQBSpan
 HumaDutNpcDeepJalIbAgeLive HumaDutMatchDecodeBus HumaDutStqFastTypeQBNoKill.
Module PipelineCrossInterval.
Import MatchFront MatchFtqRead NpcDeepJalIbAgeLive NpcDeepJalIbAgeNext.
Lemma unique s j q h r:MatchFtqOrigin.last_write s j q h -> MatchFtqOrigin.last_write s j q r -> h=r.
Proof.
 intros (H&W&M) (R&Y&V). destruct (Nat.lt_trichotomy h r) as [A|[A|A]];[|exact A|].
 - specialize (M r ltac:(lia)). congruence.
 - specialize (V h ltac:(lia)). congruence.
Qed.
Theorem range init env s j t i h r x:
 DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j ->
 ContGate.rst (fst(s j))=true -> ContGate.active (fst(s j)) O=true ->
 ContLast.latest s j t i ->
 MatchFtqOrigin.last_write s t (ftq (cycle s t) i) h ->
 MatchFtqOrigin.last_write s j (ftq (cycle s j) O) r ->
 PipelineAdjacentFlow.redirect s t i=Some x ->
 (h<x<r)%nat /\ MatchDecodeBus.powered (env x)=true /\ clear (cycle s x)=true.
Proof.
 intros L N R A Last H K D.
 destruct (PipelineCrossRob.pair _ _ _ _ _ _ L N R A Last) as (a&m&b&l&B&C&Rel).
 destruct Last as (J&T&(I&V&_)&_).
 pose proof (WbRobRetained.prefix _ _ _ _ t L ltac:(lia)) as Lt.
 assert (Nt:StqFastTypeQNoA.rv32im s t) by (intros y z W;apply N;lia).
 destruct (PipelineCrossRedirect.recover _ _ _ _ _ _ _ _ Lt Nt I T V B D) as (X&F&Q).
 destruct (PipelineAdjacentOrigin.from_slot _ _ _ _ Lt Nt i a m I B) as [U (c&Y&E)].
 destruct (PipelineAdjacentOrigin.from_slot _ _ _ _ L N O b l ltac:(lia) C) as [U' (d&Y'&E')].
 destruct (PipelineAdjacentSpan.birth _ _ _ _ Lt _ _ _ U E) as (h'&[P _]&H').
 destruct (PipelineAdjacentSpan.birth _ _ _ _ L _ _ _ U' E') as (r'&[P' Run]&K').
 pose proof (unique _ _ _ _ _ H H') as Eh. subst h'.
 pose proof (unique _ _ _ _ _ K K') as Er. subst r'.
 pose proof (StqFastTypeQBTime.rename_bound _ _ _ _ Y) as Y0.
 pose proof (proj1 (proj1 C)) as Lb.
 pose proof (WbRobRetained.prefix _ _ _ _ x L ltac:(lia)) as Lx.
 destruct (Frame.at_edge _ _ _ _ Lx) as [g G].
 destruct (proj1 (proj2 (proj1 B)) x ltac:(lia)) as (Power&Flush&_).
 pose proof (PipelineCrossCorrection.recovery _ _ _ _ _ _ _ _ Lt I B X F Q) as M.
 assert (Before:(x<S b)%nat).
 { destruct (Nat.lt_trichotomy x (S b)) as [Y1|[Y1|Y1]];[assumption| |].
   - destruct (proj1 (proj2 C)) as [Lim En]. rewrite <-Y1 in En.
     pose proof (proj2 (proj1 (RobOffers.eligible _ _ G _ Lim En))). congruence.
   - assert (Order:StqFastTypeQBOrder.younger (S a) m (S b) l).
     { unfold StqFastTypeQBOrder.younger,PipelineAdjacentRob.relation in *. lia. }
     pose proof (StqFastTypeQBPaidResident.prior _ _ _ _ _ _ _ _ _ _ Lx
       (PipelineAdjacentMiss.earlier _ _ _ _ _ _ x B ltac:(lia))
       (PipelineAdjacentMiss.earlier _ _ _ _ _ _ x C ltac:(lia)) Order) as Min.
     pose proof (StqFastTypeQRRepair.repair _ _ G M Flush) as Repair.
     pose proof (SharedIssue.redirects _ _ _ _ L (or_intror (FrontRetired.history _ _ _ _ L N))
       x ltac:(lia) Power Repair) as Window.
     destruct (StqFastTypeQBBirth.physical _ _ G Window) as [_ [Offset _]].
     pose proof (proj2 (proj2 (proj1 (proj2 (proj1 C)) x ltac:(lia)))) as Res.
     pose proof (PipelineAdjacentMiss.bounded _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S x) L ltac:(lia))
       Power Repair Res) as Max.
     rewrite Q in Offset. lia. }
 assert (Cut:(x<d)%nat).
 { destruct (Nat.lt_ge_cases x d);[assumption|].
   destruct (StqFastTypeQBSpan.dispatch_safe _ _ _ _ _ _
     (WbRobRetained.prefix _ _ _ _ (S b) L ltac:(lia)) ltac:(lia) (proj1 (proj2 C)) Y' x ltac:(lia))
      as (_&_&No). congruence. }
 split;[|exact (conj (NpcDeepJointRedirect.active _ _ Power) F)].
 destruct (Nat.lt_ge_cases x r);[lia|].
 specialize (Run x ltac:(lia)). unfold running in Run. unfold cycle in Run. rewrite F,andb_false_r in Run. discriminate.
Qed.
Theorem between init env s j t i h r x:
 DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j ->
 ContGate.rst (fst(s j))=true -> ContGate.active (fst(s j)) O=true ->
 ContLast.latest s j t i -> PipelineCrossPacket.pair_info env s j t i ->
 MatchFtqOrigin.last_write s t (ftq (cycle s t) i) h ->
 MatchFtqOrigin.last_write s j (ftq (cycle s j) O) r ->
 PipelineAdjacentFlow.redirect s t i=Some x ->
 (h<x<r)%nat /\ MatchDecodeBus.powered (env x)=true /\ clear (cycle s x)=true.
Proof. intros L N R A Last _ H K D. exact (range _ _ _ _ _ _ _ _ _ L N R A Last H K D). Qed.
End PipelineCrossInterval.
