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
From Huma Require Import HumaDutNpcDeepJointIsolation HumaDutStqFastTypeQPlain HumaDutStqFastTypeQRProof.
From Huma Require Import HumaDutStqFastTypeQBAgree HumaDutStqFastTypeQBJointRedirect HumaDutStqFastTypeQNoA HumaDutNpcDeepJointNext.
From Huma Require Import HumaDutStqFastTypeQBFusion HumaDutStqFastTypeQBRedirectStep HumaDutNpcDeepMaskShared HumaDutGprOriginCommit.
From Huma Require Import HumaDutStqFastTypeQBUnited HumaDutNpcDeepTagUnited HumaDutStqFastTypeQBCpControl HumaDutNpcDeepJalControl.
From Huma Require Import HumaDutStqFastTypeQBReleaseControl HumaDutNpcDeepJalFront HumaDutNpcDeepJalWriteControl
 HumaDutWbRobRetained HumaDutStqFastTypeQBCpFlush.
From Huma Require Import HumaDutFrontJal HumaDutNpcDeepJalPdControl HumaDutStqFastTypeQBPaidControl.
From Huma Require Import HumaDutNpcDeepJalIqControl HumaDutStqFastTypeQBPipeControl.
Module SharedIssue.
Import NpcDeepRecord NpcDeepQueue NpcDeepDecision NpcDeepRelay NpcDeepAgree NpcDeepRob NpcDeepJointNext.
Definition legacy env s j :=
 StqFastTypeQBFusion.obligations env s j /\
 (NpcDeepMaskShared.history s j \/ StqFastTypeQBRedirectStep.recovery s j).
Definition predecode env s j := NpcDeepJalIqControl.fetch env s j \/ FrontJal.fetch env s j \/ NpcDeepJalPdControl.fetch env s j.
Definition frontend env s j :=
 predecode env s j \/ NpcDeepJalWriteControl.fetch s j \/ NpcDeepJalFront.fetch s j.
Definition physical_source env s j := frontend env s j \/ StqFastTypeQBCpControl.local env s j.
Definition history env s j := StqFastTypeQNoA.rv32im s j /\
 ((physical_source env s j) \/ legacy env s j).
Lemma fetch init env s j : DutTrace.legal init env s j -> frontend env s j ->
 NpcDeepJalFront.fetch s j.
Proof.
 intros L [F|[B|B]].
 - apply (NpcDeepJalPdControl.recover _ _ _ _ L).
   destruct F as [F|[F|F]].
   + exact (NpcDeepJalIqControl.predecode _ _ _ _ L F).
   + exact (FrontJal.decode _ _ _ _ L F).
   + exact F.
 - intros k l t m K I V Y X. exact (NpcDeepJalWriteControl.recover init env s k _
     (WbRobRetained.prefix _ _ _ _ k L ltac:(lia)) (B k l t m K I V Y X)).
 - exact B.
Qed.
Lemma physical init env s j : DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j ->
 physical_source env s j -> StqFastTypeQBCpControl.local env s j.
Proof.
 intros L A [F|R];[|exact R].
 pose proof (StqFastTypeQNoA.plain _ _ _ _ L A) as N.
 exact (NpcDeepJalControl.reduce _ _ _ _ L N
   (StqFastTypeQBReleaseControl.reduce _ _ _ _ L N
     (StqFastTypeQBPipeControl.reduce _ _ _ _ L N (fetch _ _ _ _ L F)))).
Qed.
Lemma protocol init env s j : DutTrace.legal init env s j -> legacy env s j ->
 StqFastTypeQBJointRedirect.local env s j.
Proof.
 intros L [B [H|R]];split;try exact B;[exact (NpcDeepMaskShared.reduce _ _ _ _ L H)|exact R].
Qed.
Lemma derive init env s j :
 DutTrace.legal init env s j -> history env s j ->
 RobHistory.redirects env s j /\ NpcDeepJointNext.context env s j.
Proof.
 intros L [A F]. pose proof (StqFastTypeQNoA.plain _ _ _ _ L A) as N.
 destruct F as [P|F].
 - destruct (NpcDeepTagUnited.shared _ _ _ _ L N (StqFastTypeQBCpControl.reduce _ _ _ _ L N (physical _ _ _ _ L A P))) as (D&_&C). exact (conj D C).
 - pose proof (protocol _ _ _ _ L F) as B.
   destruct (StqFastTypeQBJointRedirect.maintained _ _ _ _ L N B) as [R P].
   exact (conj R (shared _ _ _ _ L R N (StqFastTypeQBAgree.past _ _ _ _ L R N P) (proj1 (proj2 B)))).
Qed.
Definition recovery env s j:=RobHistory.redirects env s j \/ history env s j.
Lemma redirects init env s j : DutTrace.legal init env s j -> recovery env s j ->
 RobHistory.redirects env s j.
Proof. intros L [R|F];[exact R|exact (proj1 (derive _ _ _ _ L F))]. Qed.
Definition origin env s j i:=GprOriginCommit.consistent env s j i \/ history env s j.
Lemma consistent init env s j i : DutTrace.legal init env s j -> origin env s j i ->
 GprOriginCommit.consistent env s j i.
Proof.
 intros L [P|F];[exact P|]. right. exact (RobHistory.valid_redirect _ _ _ _ (proj1 (derive _ _ _ _ L F))).
Qed.
Definition aligned env snapshots j old st i :=
  let n:=RobPhysical.index old i in
  (history env snapshots j \/ NpcDeepJointNext.context env snapshots j) /\
  NpcDeepJointIsolation.partial snapshots j n /\
  valid (Npc.ty old i) (NpcDeepQueue.decoded env snapshots j i) /\
  forall k l, source snapshots j old i (S k) l ->
    flag (fst (snapshots k)) (RobExecute.issued l) = true ->
    RobIssueData.source (fst (snapshots k)) l = RobProgress.address old (Z.of_nat i) ->
    route env snapshots j i k l st.
Definition paths env snapshots j old st i :=
  if CsrIrq.taken old || CsrIrq.synchronous old then IrqPolicy.paths old st i
  else if negb (word old 89879 =? 0) then Redirect.chosen old = NpcNextControl.successor old st i
  else if Npc.ctl old i then (aligned env snapshots j old st i \/ NpcDeepEpochNext.aligned env snapshots j old st i)
  else PclenQueue.regular env snapshots j st i /\ PclenSharedNext.fallback env snapshots j i.
Theorem reduce seed env snapshots j :
  DutTrace.legal seed env snapshots (S j) ->
  let st:=fst (snapshots (S j)) in let old:=fst (snapshots j) in
  let i:=Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) old i ->
  IrqPolicy.arbitration old st -> ModeNextPolicy.route old st i ->
  (CsrIrq.taken old = false -> PhysicalChecker.matching old st i) ->
  (LdEnable.trap old = false -> MemStep.contract snapshots j i) ->
  paths env snapshots j old st i -> IrqPolicy.paths old st i.
Proof.
 intros L st old i E A R I M P.
 apply (NpcDeepJointNext.reduce _ _ _ _ L E A R I M).
 unfold paths in P. change (NpcDeepJointNext.paths env snapshots j old st i).
 unfold NpcDeepJointNext.paths.
 destruct (CsrIrq.taken old || CsrIrq.synchronous old);[exact P|].
 destruct (negb (word old 89879 =? 0));[exact P|].
 destruct (Npc.ctl old i);[|exact P].
 destruct P as [[[B|B] U]|P];[left|now left|now right].
 exact (conj (proj2 (derive _ _ _ _ (DutEdge.previous _ _ _ _ L) B)) U).
Qed.
End SharedIssue.
