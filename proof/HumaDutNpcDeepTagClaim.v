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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutStateNextBundlePins HumaDutStateNextBundle HumaDutPc
 HumaDutStateNextRefine HumaDutStateNextOverwrite HumaDutStateNextCollision
 HumaDutArb HumaDutArbWriter HumaDutArbHistory HumaDutArbResults HumaDutArbReplay HumaDutPrfWriter.
From Huma Require Import HumaDutStateNextTimeline HumaDutStateNextVisible
 HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutWbRobOrigin HumaDutWbRobRetained
 HumaDutRobDonePhysical HumaDutRobDoneCursor HumaDutRobDonePort HumaDutMatchDispatch.
From Huma Require Import HumaDutStateNextOwner HumaDutStateNextProducer HumaDutWbRobEdge
  HumaDutWbRobAlloc HumaDutWbRobTagTrace HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutStateNextLocal HumaDutStateNextAge HumaDutStateNextInvariant
 HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite
 HumaDutWbRobEnqueue HumaDutWbRobOwned HumaDutWbRobDispatch HumaDutWbRobGeneration
 HumaDutWbRobHistory HumaDutWbRobOrdinary HumaDutRobDoneEnqueue HumaDutRobDoneRetention
 HumaDutRobDoneAllocation HumaDutRobDoneSurvivor HumaDutRobDoneHistory.
From Huma Require Import HumaDutWbRobMask HumaDutGprOrigin HumaDutGprOriginCert
 HumaDutGprOriginMatch HumaDutMatchDecode HumaDutTrapLogic HumaDutReadRoute.
From Huma Require Import HumaDutGprPermitTree.
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchReplay HumaDutGprPermitEval
 HumaDutMatchPath HumaDutMatchMux HumaDutGprCommit HumaDutWb.
From Huma Require Import HumaDutGprPermitFlow HumaDutGprPermitPins HumaDutMatchRoutes
 HumaDutGprOriginLink HumaDutReclaim HumaDutArbKill HumaDutCsrIrq.
Import GprPermitTree GprPermitFast GprPermitEval.





From Huma Require Import HumaDutStqFastTypeFault.
From Huma Require Import HumaDutGprAddr HumaDutRdPlan HumaDutRdLookup HumaDutRdDecode HumaDutNoWrite
 HumaDutUpper HumaDutResultRd HumaDutLoadDecode HumaDutUValue.
From Huma Require Import HumaDutGprOriginCommit HumaDutFetchLine HumaDutExLoadReplay HumaDutChecker
 HumaDutCapture0.
From Huma Require Import HumaDutStqFastTypePf HumaDutCsrEvent HumaDutGprSplit HumaDutGprData
 HumaDutGprTrace HumaDutRobMask.
From Huma Require Import HumaDutStqFastTypeRetire HumaDutLdEnable HumaDutLdStep HumaDutRdStep
 HumaDutExDivRoute HumaDutWbRobExplain HumaDutWbRobExecution HumaDutWbRobTransition
 HumaDutWbRobLoadFire HumaDutWbRobFall HumaDutWbRobNonzero HumaDutWbRobExclusive HumaDutWbRobPacket
 HumaDutWbRobCommit HumaDutWbRob HumaDutArbIssue HumaDutArbExec HumaDutArbInteger HumaDutArbProducer
 HumaDutArbKill.
From Huma Require Import HumaDutStq HumaDutStqUpdate HumaDutStqWrite HumaDutRobDoneTally
 HumaDutRobDoneOffers.
From Huma Require Import HumaDutRobDoneExecute.

From Huma Require Import HumaDutNpcDeepBackRead HumaDutMatchPipeEdge HumaDutRobDoneHead
 HumaDutNpcDeepLaunch HumaDutNpcNextOrigin.
From Huma Require Import HumaDutRobDoneSend.
From Huma Require Import HumaDutNpcDeepPickAssignment.
From Huma Require Import HumaDutRobDoneDispatch HumaDutRobDoneIssueData.
From Huma Require Import HumaDutMatchFtqLogic.
From Huma Require Import HumaDutExLoadBits.
From Huma Require Import HumaDutNpcDeepLifeGiven HumaDutWbRobEnqueue.
From Huma Require Import HumaDutNpcDeepLifeRow.
From Huma Require Import HumaDutNpcDeepRelay HumaDutRobDoneIssue HumaDutRobDoneExecute HumaDutInput
 HumaDutRetire.
From Huma Require Import HumaDutNpcDeepJointLaunch HumaDutNpcDeepJointAlive HumaDutNpcDeepJointAll
 HumaDutNpcDeepJointBlock HumaDutNpcDeepJointWait HumaDutNpcDeepJointRedirect
 HumaDutNpcDeepEpochEarlier HumaDutNpcDeepLifeWait HumaDutNpcDeepLifeWindow HumaDutRobDoneHistory
 HumaDutRobDoneRecovery HumaDutRobDoneLaunch HumaDutRobDoneRedirect HumaDutRobDonePacket
 HumaDutRobDoneWinner HumaDutRobDonePhysical HumaDutWbRobEdge HumaDutRobDoneProgress.
Module NpcDeepTagClaim.
Import NpcDeepLifeWindow NpcDeepLifeWait NpcDeepJointAlive WbRobRetained.
Definition claim (s:nat->IFF) k l n t m :=
 WbRobEnqueue.targets (fst(s(S t))) n m /\ NpcDeepLifeGiven.branch (fst(s(S t))) m /\
 NpcDeepPickAssignment.path s t m k l /\ unallocated s (S(S t)) (S k) n.
Theorem issue init env s k l :
 DutTrace.legal init env s (S k) -> windows env s k ->
 NpcDeepJointAll.recovery s k ->
 MatchDecodeBus.powered (env k)=true -> flag (fst(s k)) (RobExecute.issued l)=true ->
 let n:=Z.to_nat (RobIssueData.source (fst(s k)) l) in
 exists t m, claim s k l n t m.
Proof.
 intros L W R K A n.
 assert (K1:(0<k)%nat).
 { destruct k;[|lia]. rewrite (MatchPipeEdge.begin_reset _ _ _ _ L) in K. discriminate. }
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (NpcDeepLifeGiven.issued _ _ _ _ _ P K1 A) as (t&m&(i&H&M&Y)&D&Br&B&E).
 pose proof (proj1 H) as T.
 assert (X:0<=RobDispatch.index (fst(s(S t))) m<128).
 { unfold RobDispatch.index. apply Z.mod_pos_bound;lia. }
 assert (N:(n<128)%nat) by (unfold n;lia).
 assert (V:WbRobEnqueue.targets (fst(s(S t))) n m).
 { split;[exact B|]. unfold n. rewrite E,Z2Nat.id by lia. reflexivity. }
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [d G].
 destruct (WbRobEnqueue.selected _ _ _ _ G N V) as [Z C].
 destruct (Frame.at_edge _ _ _ _ P) as [e J].
 pose proof (NpcDeepLifeRow.duration _ _ _ _ _ _ P H
  (NpcDeepBackRead.current _ _ l _ J (proj1 (proj2 H)) Y)) as Run.
 assert (History:NpcDeepEpochEarlier.history s n (S t) k).
 { intros p b Q Hit. pose proof (prefix _ _ _ _ (S p) L ltac:(lia)) as P0.
   destruct (NpcDeepEpochEarlier.launch _ _ _ _ _ _ P0 Hit) as (_&K0&A0&Tag).
   pose proof (proj1 (NpcDeepJointLaunch.issued _ _ _ _ b P0
     ltac:(intros x I0;apply W;lia) ltac:(intros x I0;apply R;lia) K0 A0)) as Y0.
   rewrite Tag,Nat2Z.id in Y0. exact Y0. }
 destruct (through init env s t k n m l L T N V Br D Run K History W
  (R k ltac:(lia) l A t m V Br D)) as [Live U].
 exists t,m. exact (conj V (conj Br (conj D U))).
Qed.
Theorem live init env s k l :
 DutTrace.legal init env s (S k) -> windows env s k ->
 NpcDeepJointAll.recovery s k ->
 DutTrace.signal (env (S k)) reset_n_id 1 1 ->
 RobExecute.candidate (fst(s(S k))) l=true ->
 let st:=fst(s k) in let n:=Z.to_nat (RobIssueData.source st l) in
 RobRecover.live (fst(s(S k))) n.
Proof.
 intros L W R T C st n. destruct (RobExecute.recent _ _ _ _ _ L C) as [P A].
 pose proof (NpcDeepJointRedirect.active env k P) as K.
 destruct (NpcDeepJointWait.pending _ _ _ _ l L W R K A) as (_ & Live & N & _).
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 assert (Run:running env s k) by exact (conj K (RobLaunch.launch _ _ l H A)).
 refine (advance _ _ _ _ _ L Run Live (retained _ _ _ _ _ L Run
  (NpcDeepJointRedirect.active env (S k) T) _ N)).
 unfold survives. rewrite (NpcDeepJointBlock.ordinary _ _ l H A). discriminate.
Qed.
End NpcDeepTagClaim.
