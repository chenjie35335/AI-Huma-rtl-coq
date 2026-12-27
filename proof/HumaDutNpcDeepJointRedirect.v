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
From Huma Require Import HumaDutNpcDeepJointLaunch HumaDutNpcDeepJointAll HumaDutNpcNextOther HumaDutNpcDeepPulse HumaDutSqNextReplay HumaDutNpcDeepEpochNext.
From Huma Require Import HumaDutRobDoneLaunch HumaDutRobDoneIndex HumaDutStqFastTypeQRProof HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutNpcDeepJointWait HumaDutRobDoneOrigin HumaDutRobDoneOccupancy.
Module NpcDeepJointRedirect.
Import NpcDeepLifeWindow NpcDeepLifeWait RobOccupancy RobRecover WbRobRetained.
Definition feedback (s:nat->IFF) j :=
 forall k l,(S(S k)<=j)%nat -> RobLaunch.launched (fst(s k)) (fst(s(S k))) l ->
 let n:=Z.to_nat (RobIssueData.source (fst(s k)) l) in
 survives (fst(s k)) n /\ survives (fst(s(S k))) n.
Lemma active (env:nat->State) k : DutTrace.signal (env k) reset_n_id 1 1 -> MatchDecodeBus.powered (env k)=true.
Proof.
 intros [_ X]. change (sfind 2 (env k)=value 1 1) in X.
 unfold MatchDecodeBus.powered,flag,word. rewrite X. reflexivity.
Qed.
Theorem contract init env s j :
 DutTrace.legal init env s (S j) ->
 NpcDeepJointAlive.windows env s j ->
 NpcDeepJointAll.recovery s j -> feedback s j -> RobLaunch.contract env s (S j).
Proof.
 intros L W R F k l Q P P1 A. destruct (F k l ltac:(lia) A) as [G G1].
 destruct A as (E & _ & X & _).
 pose proof (prefix _ _ _ _ (S k) L ltac:(lia)) as K.
 destruct (NpcDeepJointWait.pending _ _ _ _ l K
  ltac:(intros u U;apply W;lia) ltac:(intros u U;apply R;lia) (active env k P) E)
 as (Y & [y [B D]] & N & M).
 assert (Run:running env s k) by exact (conj (active env k P) X).
 pose proof (retained _ _ _ _ _ K Run (active env (S k) P1) G N y B D) as T.
 destruct (NpcDeepLifeWindow.next _ _ _ _ K Run) as (_&C&H&Z).
 exists y. split;[exact B|]. split;[exact (eq_trans D Y)|]. split.
 - split;[left;exact N|intros I;exact (G I y B D)].
 - split;[left;exact M|]. intros I. apply (G1 I).
   + unfold RobCapacity.bounded in C.
     destruct (flag (fst(s k)) 57664) eqn:V;[|lia].
     destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ K)) as [d J].
     pose proof (RobRecover.suspended _ _ J V). lia.
   + rewrite (RobOrigin.move _ _ _ H).
     replace (used (fst(s k))+(y-used (fst(s k)))) with y by lia. exact D.
Qed.
Theorem more init env s j :
 DutTrace.legal init env s (S j) -> RobHistory.redirects env s j ->
 StqFastTypeQPlain.no_atomic s j -> StqFastTypeQRProof.local env s j ->
 NpcDeepJointAll.recovery s j -> feedback s j -> RobHistory.redirects env s (S j).
Proof.
 intros L D N A R F.
 pose proof (proj2 (StqFastTypeQRProof.maintained _ _ _ _ (DutEdge.previous _ _ _ _ L) D N A)) as W.
 exact (RobLaunch.redirects _ _ _ _ L (contract _ _ _ _ L W R F)).
Qed.
End NpcDeepJointRedirect.
