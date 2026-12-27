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
From Huma Require Import HumaDutNpcDeepJointNext HumaDutPipelineAdjacent HumaDutPipelineExtend HumaDutContNextGate HumaDutContAdjacent HumaDutFrontRetired HumaDutStqFastTypeQNoA HumaDutPipelineLoad HumaDutPipelineFlow HumaDutSharedIssue HumaDutNpcDeepJalRecOperands HumaDutNpcDeepLdFlow HumaDutNpcDeepLdPolicy HumaDutNpcDeepLdIssue HumaDutNpcDeepLdFinish HumaDutNpcDeepLdDefer HumaDutNpcDeepLdBrControl HumaDutRobDoneGrant HumaDutPclenShared.
Module PipelineAdjacentControl.
Import ContGate NpcDeepRecord NpcDeepRob NpcDeepAgree.
Lemma issued start env snapshots j i k l :
 DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
 let old:=fst (snapshots j) in
 Priority.event (env j) (env (S j)) old i -> Npc.ctl old i=true ->
 source snapshots j old i (S k) l ->
 NpcDeepJointNext.context env snapshots j ->
 NpcDeepStable.retained snapshots k j (MatchFtqRead.ftq old i) ->
 pointer snapshots k l j i.
Proof.
 intros L I old E C O [F G] R.
 destruct (NpcDeepRecord.retired _ _ _ _ _ _ _ L E C O) as (A & T & _).
 fold old in T. rewrite <- (RobProgress.index old i) in T.
 destruct (NpcNextOrigin.source _ _ _ _ _ O) as (K&U&Hit&_).
 pose proof (WbRobRetained.prefix _ _ _ _ (S k) L ltac:(lia)) as Lk.
 destruct (NpcDeepEpochEarlier.launch _ _ _ _ _ _ Lk Hit) as (_ & K0 & _).
 pose proof (proj1 (NpcDeepJointLaunch.issued _ _ _ _ l Lk
  ltac:(intros p Q;apply F;lia) ltac:(intros p Q;apply G;lia) K0 A)) as X.
 rewrite T,Nat2Z.id in X.
 destruct X as (t&m&[[[H [Z Y]] J] M]&D).
 assert (W:NpcDeepPickUnique.allocated snapshots j (RobPhysical.index old i) t m).
 { split;[|exact M]. split;[|exact J]. split;[lia|]. split;[exact Z|].
   intros p Q. destruct (Nat.lt_ge_cases p (S k));[apply Y|apply U];lia. }
 pose proof (proj2 (positive _ _ _ _ _ _ _ L E C O)) as K1.
 pose proof (proj1 (proj2 (decoded _ _ _ _ _ L I E C))) as Y1.
 set (z:=packet snapshots j i) in *.
 change (NpcDeepInverse.branch (Npc.ty old i)=true) in C.
 fold old in Y1. rewrite Y1 in C. assert (NZ:z<>0) by (intro Z0;rewrite Z0 in C;discriminate C).
 destruct (NpcDeepIqLatest.newest snapshots j (RobPhysical.index old i) NZ)
   as (u&v&Route&Bound&Eq&Run).
 change (z=word (fst (snapshots u)) (MatchDecodeBus.in_key v)) in Eq.
 destruct (NpcDeepPickUnique.unique _ _ _ _ _ _ _ (conj Route Bound) W) as [-> ->].
 destruct (RobPhysical.event _ _ _ _ _ L E) as (_ & V & _).
 assert (N:(RobPhysical.index old i<128)%nat) by exact (proj1 (RobPort.coordinates _ _ V I)).
 pose proof (NpcDeepPickAssignment.recover start env snapshots j (RobPhysical.index old i) t m k l (DutEdge.previous _ _ _ _ L) N ltac:(lia) Bound Route ltac:(rewrite Eq in C;exact C) D) as Path.
 pose proof (NpcDeepIqPull.trace _ _ _ _ _ _ _
   (WbRobRetained.prefix _ _ _ _ k L ltac:(lia)) (fun q (Q:(S t<=q<k)%nat)=>Run q ltac:(lia)) Path) as Y2.
 rewrite <- Eq in Y2. destruct (Y2 C) as (_ & _ & _ & G0 & T0).
 destruct j as [|j];[lia|].
 pose proof (DutEdge.previous _ _ _ _ L) as V0.
 split;[|split;[|exact R]].
 - rewrite G0. symmetry. exact (NpcDeepIqTag.read _ _ _ _ _ NpcDeepIqTagCert.Group V0 I).
 - rewrite T0. symmetry. exact (NpcDeepIqTag.read _ _ _ _ _ NpcDeepIqTagCert.Slot V0 I).
Qed.
Lemma source_at init env s j :
 DutTrace.legal init env s (S j) -> StqFastTypeQNoA.rv32im s j ->
 let i:=Slots.slot (env (S j)) in let old:=fst(s j) in
 Priority.event (env j) (env (S j)) old i -> Npc.ctl old i=true -> CsrIrq.taken old=false ->
 exists k l, (S k<j)%nat /\ source s j old i (S k) l /\
 NpcNextBru.addr (fst(s(S k))) l=cur old i /\
 NpcNextBru.short (fst(s(S k))) l=(word old (Npc.rvc i)=?1) /\
 Npc.target old i=NpcNextBru.diag (fst(s(S k))) l.
Proof.
 intros L N i old E C T.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (FrontRetired.history _ _ _ _ P N) as H.
 pose proof (proj2 (SharedIssue.derive _ _ _ _ P H)) as X.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as Q.
 pose proof (NpcDeepLdFlow.controls _ _ _ _ P
    (NpcDeepLdPolicy.reduce _ _ _ _ P (NpcDeepLdIssue.reduce _ _ _ _ P Q
      (NpcDeepLdFinish.reduce _ _ _ _ P Q
       (NpcDeepLdDefer.reduce _ _ _ _ P (PipelineFlow.automatic _ _ _ _ P Q)))))) as D.
 pose proof (proj1 (PipelineLoad.isolation _ _ _ _ i L N D E C)) as U.
 destruct (NpcDeepProtect.present _ _ _ _ _ L E T C (NpcDeepExposed.sufficient _ _ _ _ _ L E C
  (NpcDeepJointIsolation.isolated _ _ _ _ _ L E C (proj1 X) U))) as (t&l&O).
 destruct (NpcDeepRecord.positive _ _ _ _ _ _ _ L E C O) as [J K].
 destruct t as [|k];[lia|].
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 pose proof (NpcDeepJalRecOperands.unchanged _ _ _ _ _ _ L E C (or_intror H)
   (FrontRetired.recovered _ _ _ _ i P H) O) as R.
 destruct (NpcDeepAgree.selected _ _ _ _ _ k l P I ltac:(lia) (issued _ _ _ _ _ _ _ L I E C O X R)) as [A B].
 destruct (NpcDeepRecord.retired _ _ _ _ _ _ _ L E C O) as (_&_&_&(_&_&_&_&PC&Short&_)&Target).
 destruct (Stq.on_trace _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S k) P ltac:(lia))) as (d&Ob&Rt).
 exists k,l. exact (conj K (conj O (conj (eq_trans PC A) (conj (eq_trans Short B)
    (eq_trans Target (eq_sym (NpcNextBru.both _ _ Ob Rt l))))))).
Qed.
End PipelineAdjacentControl.
