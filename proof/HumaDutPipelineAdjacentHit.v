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
From Huma Require Import HumaDutPipelineAdjacentEnd HumaDutPipelineAdjacentOrigin HumaDutMatchRobPath HumaDutNpcDeepJalIbAgeLive.
Module PipelineAdjacentHit.
Import MatchFtqRead PipelineAdjacentPredict PipelineAdjacentRedirect.
Lemma witness init env s k l :
 DutTrace.legal init env s (S k) -> StqFastTypeQNoA.rv32im s (S k) ->
 DutTrace.signal (env (S k)) reset_n_id 1 1 ->
 let st:=fst(s(S k)) in RobExecute.candidate st l=true ->
 PipelineAdjacentAge.witness env s (S k) (if l then 236664 else 236635) (RobIssue.feedback l).
Proof.
 intros L N R st C.
 destruct (PipelineAdjacentCandidate.owner _ _ _ _ _ L N R C) as (t&m&O&X).
 exists t,m. exact (conj O (PipelineAdjacentEpoch.epoch _ _ _ _ _ _ _ _ L C X)).
Qed.
Lemma ordered init env s k l :
 DutTrace.legal init env s (S k) -> StqFastTypeQNoA.rv32im s (S k) ->
 DutTrace.signal (env (S k)) reset_n_id 1 1 -> ~ inversion (fst(s(S k))) l.
Proof.
 intros L N R (A&B&C&D).
 destruct (PipelineAdjacentAge.compare _ _ _ _ L (witness _ _ _ _ false L N R A)
    (witness _ _ _ _ true L N R B)) as [X Y].
 destruct l;[exact (Z.lt_asymm _ _ (proj1 Y C) D)|exact (Z.lt_asymm _ _ (proj1 X C) D)].
Qed.
Theorem hit init env s j i k l :
 DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j -> (i<7)%nat ->
 let st:=fst(s j) in rst st=true -> active st (S i)=true ->
 ftq st i=ftq st (S i) -> NpcDeepRecord.source s j st i (S k) l ->
 miss (fst(s(S k))) l=false.
Proof.
 intros L N I st R A F O.
 destruct (miss _ _) eqn:M;[|reflexivity].
 destruct (PipelineAdjacentMiss.inversion_only _ _ _ _ L N i I R A (or_introl F) k l O M) as [Power U].
 pose proof (proj1 (NpcNextOrigin.source _ _ _ _ _ O)) as K.
 exact (False_rect _ (ordered _ _ _ _ l (WbRobRetained.prefix _ _ _ _ (S k) L ltac:(lia))
   ltac:(intros p m P;apply N;lia) Power U)).
Qed.

Theorem redirect init env s j i k l :
 DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j -> (i<7)%nat ->
 let st:=fst(s j) in rst st=true -> active st (S i)=true ->
 NpcDeepRecord.source s j st i (S k) l -> miss (fst(s(S k))) l=true ->
 exists a b,PipelineAdjacentEnd.flushed env s j i a b.
Proof.
 intros L N I st R A O M.
 destruct (PipelineAdjacentOrigin.pair _ _ _ _ L N i I R A) as [_ [_ (a&m&b&n&D&E&_)]].
 destruct (PipelineAdjacentEnd.uninterrupted _ _ _ _ _ _ _ _ _ L N I R A D E) as [U|V].
 - exfalso.
   assert (W:forall a' m' b' n',MatchRobPath.retired env s j i=Some(a',m') ->
      MatchRobPath.retired env s j (S i)=Some(b',n') ->
      forall v,(a'<=v<b')%nat -> NpcDeepJalIbAgeLive.running env s v=true).
   { intros a' m' b' n' X Y. rewrite D in X. rewrite E in Y.
     injection X as <- <-. injection Y as <- <-. exact U. }
   destruct (PipelineAdjacentMiss.inversion_only _ _ _ _ L N i I R A (or_intror W) k l O M) as [Power Bad].
   pose proof (proj1 (NpcNextOrigin.source _ _ _ _ _ O)) as K.
   exact (ordered _ _ _ _ l (WbRobRetained.prefix _ _ _ _ (S k) L ltac:(lia))
      ltac:(intros p z P;apply N;lia) Power Bad).
 - now exists a,b.
Qed.
End PipelineAdjacentHit.
