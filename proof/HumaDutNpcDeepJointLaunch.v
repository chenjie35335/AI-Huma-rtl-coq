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
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneWinner HumaDutRobDoneGrant HumaDutRobDoneHead
 HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutInput HumaDutRetire HumaDutWbBase.
From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextPacket HumaDutRobDoneIssue
 HumaDutNpcNextHistory HumaDutNpcNextOrigin HumaDutNpcNextPort HumaDutNpcNextLife
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract.
From Huma Require Import HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond.
From Huma Require Import HumaDutNpcDeepRelay HumaDutNpcNextRead HumaDutNpcNextTable
 HumaDutNpcNextStage HumaDutNpcNextCapture HumaDutNpcNextReplay HumaDutNpcNextPorts
 HumaDutNpcNextPending HumaDutPrfEdge HumaDutRobDonePhysical HumaDutRobDoneProgress HumaDutStq HumaDutNpc.
From Huma Require Import HumaDutNpcDeepRecord HumaDutNpcNextImm HumaDutNpcNextField HumaDutNpcNextControl
 HumaDutPclenDecode HumaDutLoadHistory HumaDutSeqTotal HumaDutSeqCompare.
From Huma Require Import HumaDutNpcDeepDecision HumaDutPclenQueue HumaDutMatchReplay HumaDutMatchRobPath
 HumaDutPclenSharedNext HumaDutModeNextPolicy HumaDutChecker HumaDutNoWrite HumaDutFetchLine HumaDutRdStep
 HumaDutIrqExact HumaDutIrqPolicy HumaDutSlotsBank0 HumaDutCapture0 HumaDutEdgeRetire HumaDutMemStep HumaDutLdEnable HumaDutRedirect.
From Huma Require Import HumaDutNpcDeepPulse HumaDutNpcDeepQuiet HumaDutNpcDeepQueue.
From Huma Require Import HumaDutNpcDeepProtect.
From Huma Require Import HumaDutNpcDeepAgree HumaDutNpcDeepExposed.
From Huma Require Import HumaDutNpcDeepFtq HumaDutNpcDeepRob HumaDutNpcDeepRaw HumaDutStqFastTypeLink.
From Huma Require Import HumaDutNpcDeepDispatch HumaDutNpcDeepIqTag HumaDutNpcDeepIqTagCert HumaDutNpcDeepIqPull HumaDutNpcDeepIqHistory HumaDutNpcDeepIqLatest HumaDutNpcDeepStable HumaDutMatchFtqRead HumaDutGprOrigin HumaDutRobDonePhysical HumaDutNpcDeepInverse HumaDutMatchDecodeBus.
From Huma Require Import HumaDutNpcDeepIqNext HumaDutNpcDeepSrcIssue.
From Huma Require Import HumaDutNpcDeepSrcNext HumaDutNpcDeepPickAssignment HumaDutWbRobLatest
 HumaDutRobDonePort HumaDutMatchRobPath HumaDutNpcDeepFlow.
From Huma Require Import HumaDutNpcDeepBackTag HumaDutNpcDeepIqStage HumaDutNpcDeepIqLayout HumaDutNpcDeepIqActive HumaDutNpcDeepPickOrder HumaDutNpcDeepPickUnique HumaDutNpcDeepPickCapacity HumaDutNpcDeepPickCircuit
 HumaDutWbRobEnqueue HumaDutWbRobEdge HumaDutRobDoneDispatch HumaDutRobDoneEnqueue HumaDutMatchPipeEdge HumaDutNpcDeepPickNext.
From Huma Require Import HumaDutNpcDeepBackOwner HumaDutNpcDeepLifeWindow HumaDutNpcDeepLifeRow
 HumaDutNpcDeepBackRead HumaDutNpcDeepLifeBudget HumaDutNpcDeepLifeShort.
From Huma Require Import HumaDutNpcDeepLifeCarry HumaDutNpcDeepLifeGiven.
From Huma Require Import HumaDutNpcDeepEpochOnce HumaDutNpcDeepEpochPut HumaDutNpcDeepPickRequest
 HumaDutNpcDeepLifeWait HumaDutNpcDeepLifeArrival HumaDutNpcNextPort HumaDutNpcNextPacket HumaDutNpcNextPending.
From Huma Require Import HumaDutNpcDeepEpochUnique.
From Huma Require Import HumaDutNpcDeepEpochEarlier HumaDutNpcDeepLifeAllocate HumaDutNpcNextDispatch HumaDutNpcNextExpect HumaDutRobDoneRecovery HumaDutRobDoneHistory HumaDutRobDoneSurvival HumaDutStateNextLocal HumaDutStqFastTypeQBranch.
From Huma Require Import HumaDutStqFastTypeQRWindow HumaDutStqFastTypeQRing HumaDutStqFastTypeQAck HumaDutStqFastTypeQFall HumaDutNpcNextCarry HumaDutNpcNextGates HumaDutNpcNextLowTable HumaDutStqFastTypeQIdentity.
From Huma Require Import HumaDutNpcDeepJointSilent HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutSqNextDispatch HumaDutWbRobOrigin HumaDutMatchMux.
From Huma Require Import HumaDutNpcDeepJointKind HumaDutRobDoneSurvivor.
From Huma Require Import HumaDutNpcDeepJointAlive.
Module NpcDeepJointLaunch.
Import NpcDeepLifeWindow NpcDeepLifeWait NpcDeepJointAlive WbRobRetained NpcDeepEpochUnique.
Definition repair (s:nat->IFF) p :=
 forall l, flag (fst(s p)) (RobExecute.issued l)=true ->
 let n:=Z.to_nat (RobIssueData.source (fst(s p)) l) in
 forall t m, WbRobEnqueue.targets (fst(s(S t))) n m ->
 NpcDeepLifeGiven.branch (fst(s(S t))) m ->
 NpcDeepPickAssignment.path s t m p l ->
 forall q,(S t<q<p)%nat -> unallocated s (S(S t)) q n ->
 survives (fst(s q)) n.
Theorem issued init env s k l :
 DutTrace.legal init env s (S k) -> windows env s k ->
 (forall p,(p<=k)%nat -> repair s p) ->
 MatchDecodeBus.powered (env k)=true ->
 flag (fst(s k)) (RobExecute.issued l)=true ->
 let n:=Z.to_nat (RobIssueData.source (fst(s k)) l) in
 owned s n k l /\ StateNextLocal.in_window (fst(s k)) n /\ NpcDeepJointSilent.branch (fst(s k)) n.
Proof.
 revert l. induction k as [k IH] using lt_wf_ind. intros l L W R K A n.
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
   pose proof (proj1 (IH p (proj2 Q) b P0
     ltac:(intros x I0;apply W;lia) ltac:(intros x I0;apply R;lia) K0 A0)) as Y0.
   rewrite Tag,Nat2Z.id in Y0. exact Y0. }
 destruct (through init env s t k n m l L T N V Br D Run K History W
  (R k ltac:(lia) l A t m V Br D)) as [Live U].
 split.
 - exists t,m. split;[|exact D]. split;[|exact (proj1 B)]. split;[|exact C].
   split;[lia|exact (conj Z U)].
 - split;[exact (proj2 (RobSurvivor.member _ _ N) Live)|].
   exact (NpcDeepJointKind.retained _ _ _ _ _ _ _ P T N V Br Run ltac:(intros x I0;apply U;lia)).
Qed.
End NpcDeepJointLaunch.
