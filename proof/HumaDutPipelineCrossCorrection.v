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
Module PipelineCrossCorrection.

Import WbRobRetained NpcDeepEpochEarlier PipelineAdjacentPredict.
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
 pose proof (proj1 (Z.eqb_eq _ _) A) as V.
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
Lemma selected k l:NpcDeepRecord.source s j st i (S k) l ->
 x=S(S k) /\ miss (fst(s(S k))) l=true /\
 word (fst(s x)) 236995=NpcNextBru.diag (fst(s(S k))) l.
Proof.
 intro O. destruct (NpcNextOrigin.source _ _ _ _ _ O) as (J&W&Hit&_).
 pose proof (recovery) as M.
 pose proof (dispatch) as Br.
 pose proof (proj1 (proj1 B)) as T.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [d0 H0].
 pose proof (proj1 (WbRobEnqueue.selected _ _ _ _ H0
   (proj1 (proj2 (WbRobGeneration.held _ _ _ _ _ _ B))) (proj2 B))) as Z.
 assert (K:(S t<S k)%nat).
 { destruct (Nat.lt_ge_cases (S t) (S k));[assumption|].
   specialize (W (S t) ltac:(lia)). unfold n in Z. congruence. }
 revert X F Q M. generalize x. intros x0 X F Q M. destruct x0 as [|[|p]];[lia|lia|].
 pose proof (prefix _ _ _ _ (S(S p)) L ltac:(lia)) as Y.
 destruct (NpcDeepTagEdge.recover _ _ _ _ Y M) as (_&V&Tag&_).
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ Y)) as [d H].
 assert (D:forall b,RobExecute.candidate (fst(s(S p))) b=true ->
    RobPacket.target (fst(s(S p)))=word (fst(s(S p))) (RobIssue.feedback b) ->
    k=p /\ l=b /\ miss (fst(s(S p))) b=true).
 { intros b C E.
   assert (U:(S t<S p)%nat).
   { destruct (Nat.eq_dec (S t) (S p)) as [Eq|Eq];[|lia].
     destruct (PipelineAdjacentCandidate.owner _ _ _ _ b (DutEdge.previous _ _ _ _ Y)
        ltac:(intros u v B0;apply N;lia) (proj1 (proj1 (proj2 (proj1 B)) (S p) ltac:(lia))) C) as (u&v&A0&_).
     unfold StqFastTypeQBBirth.slot in Q. rewrite Tag,E in Q.
     rewrite Q in A0. destruct (WbRobGeneration.held _ _ _ _ _ _ A0) as (_&_&_&Live).
     pose proof (NpcDeepLifeWindow.occupied _ _ _ _ _ Y ltac:(lia) Live
       (proj1 (proj2 (WbRobGeneration.held _ _ _ _ _ _ B)))) as G.
     rewrite Eq in Z. congruence. }
   rewrite (PipelineAdjacentRedirect.valid _ _ b H) in C. apply andb_true_iff in C as [En Miss].
   assert (W0:seen s n p b).
   { unfold seen,NpcNextPort.hit. apply andb_true_iff. split;[exact En|]. apply Z.eqb_eq.
     unfold StqFastTypeQBBirth.slot in Q. rewrite Tag,E in Q.
     assert (Nonneg:0<=word (fst(s(S p))) (RobIssue.feedback b)).
     { destruct b;[exact (proj1 (proj1 (PhysicalPc.get _ _ H 236665 7 849 693 ltac:(vm_compute;auto))))|
         exact (proj1 (proj1 (PhysicalPc.get _ _ H 236636 7 849 664 ltac:(vm_compute;auto))))]. }
     rewrite <-Q,Z2Nat.id by exact Nonneg. destruct b;reflexivity. }
   destruct (PipelineAdjacentSingle.unique _ _ _ _ _ _ _ L N B k l p b Br ltac:(lia) Hit ltac:(lia) W0) as [J0 J1].
   exact (conj J0 (conj J1 Miss)). }
 assert (G:word (fst(s(S(S p)))) 236995=NpcNextBru.diag (fst(s(S k))) l).
 { rewrite (PipelineAdjacentRecoveredPc.recover _ _ _ _ Y M).
   apply (PipelineAdjacentRecoveredPc.selected _ _ _ H V). intros b C E.
   destruct (D b C E) as [-> [-> _]]. reflexivity. }
 destruct (RobPacket.chosen _ _ H V) as [[C E]|[C E]].
 - destruct (D false C E) as [K0 [L0 M0]]. subst k l. exact (conj eq_refl (conj M0 G)).
 - destruct (D true C E) as [K0 [L0 M0]]. subst k l. exact (conj eq_refl (conj M0 G)).
Qed.
Theorem redirect : Npc.ctl st i=true /\ PipelineAdjacentFlow.redirect s j i=Some x /\
 word (fst(s x)) 158389=Npc.target st i.
Proof.
 pose proof control as C.
 destruct (PipelineCrossControl.resolved _ _ _ _ i L N I R A Z0 C) as (k&l&J&O&_).
 destruct (selected _ _ O) as (Tx&M&D).
 split;[exact C|]. split.
 { unfold PipelineAdjacentFlow.redirect,NpcDeepRecord.source in *. cbv zeta.
   fold st in O |- *. now rewrite C,O,M,Tx. }
 assert (PC:Npc.target st i=NpcNextBru.diag (fst(s(S k))) l).
 { destruct (PipelineExtend.extend _ _ _ _ i L N ltac:(lia) R
     (proj1 (Z.eqb_eq _ _) A)) as (e&u&K&_&E&_&Y).
   pose proof (NpcDeepRecord.retired _ _ _ _ i k l K E) as H. cbv zeta in H.
   rewrite (proj1 (Y j (le_n j))),(proj1 (Y (S k) ltac:(lia))) in H.
   unfold NpcDeepRecord.source in H.
   rewrite (PipelineAdjacentResolution.same s u j _ ltac:(intros;apply Y;lia)) in H.
   destruct (H C O) as (_&_&_&_&T0).
   destruct (Stq.on_trace _ _ _ _ (prefix _ _ _ _ (S k) L ltac:(lia))) as (d&H0&U).
   exact (eq_trans T0 (eq_sym (NpcNextBru.both _ _ H0 U l))). }
 rewrite PC,<- D.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ x L ltac:(lia))) as [d H].
 pose proof (proj1 (proj2 (proj1 (proj2 (proj1 B)) x ltac:(lia)))) as V.
 pose proof (proj2 (LoadLogic.mux d (fst(s x)) H 158389 380 153 32 89879 (node 331438) (node 236995) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia)
    (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto))
    (PhysicalPc.get _ _ H 331438 32 378 32 ltac:(vm_compute;auto))
    (PhysicalPc.get _ _ H 236995 32 849 1023 ltac:(vm_compute;auto)))) as Mu.
 rewrite V in Mu. unfold word at 1. rewrite (WbBase.observed_pin _ _ _ _ _ Mu). reflexivity.
Qed.
End Cycle.
End PipelineCrossCorrection.
