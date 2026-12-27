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
From Huma Require Import HumaDutPipelineAdjacentControl HumaDutPipelineAdjacentPredict
 HumaDutPipelineAdjacentResolution HumaDutNpcDeepJalRelay HumaDutNpcDeepJalRead
 HumaDutNpcDeepJalWriteEdge HumaDutNpcDeepJalWriteLatch HumaDutPclenRead
 HumaDutMatchFtqRead HumaDutNpcDeepJalDirection HumaDutNpcDeepJalTarget.
Module PipelineAdjacentDirection.
Import ContGate MatchFtqRead PipelineAdjacentPredict.
Lemma preserved init env s j k q a:
 DutTrace.legal init env s j -> (k<=j)%nat -> 0<=q<64 -> NpcDeepStable.retained s k j q ->
 NpcDeepJalRead.dir (fst(s k)) q a=NpcDeepJalRead.dir (fst(s j)) q a /\
 NpcDeepJalRead.target (fst(s k)) q=NpcDeepJalRead.target (fst(s j)) q.
Proof.
 induction j as [|j IH];intros L K Q R.
 - replace k with O by lia. split;reflexivity.
 - destruct (Nat.eq_dec k (S j)) as [->|J];[split;reflexivity|].
   pose proof (NpcDeepJalWriteEdge.direction _ _ _ _ _ L Q) as D.
   pose proof (NpcDeepJalWriteEdge.target _ _ _ _ _ L Q) as T.
   cbv zeta in D,T. rewrite (R j ltac:(lia)) in D,T.
   unfold NpcDeepJalRead.dir,NpcDeepJalRead.target.
   unfold NpcDeepJalWriteDirection.row in D. unfold NpcDeepJalWriteTarget.row in T.
   rewrite D,T. exact (IH (DutEdge.previous _ _ _ _ L) ltac:(lia) Q ltac:(intros t X;apply R;lia)).
Qed.
Lemma latch init env s k l: DutTrace.legal init env s (S k) ->
 NpcNextPacket.issued (fst(s(S k))) l=true ->
 predicted (fst(s(S k))) l=NpcDeepJalRelay.direction (fst(s k)) l /\
 destination (fst(s(S k))) l=NpcDeepJalRelay.predicted (fst(s k)) l.
Proof.
 intros L W. set (st:=fst(s k)).
 destruct (NpcDeepLaunch.recent _ _ _ _ _ L W) as [R I].
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [g [G [A D]]].
 pose proof (ArbBus.driven g st _ _ _ _ true G (eq_trans (A _ _ _ Retire.reset_row) (proj2 R))
    (RobIssue.good_packet l) ltac:(destruct l;vm_compute;reflexivity) (RobIssue.eqn_addr l)) as X.
 pose proof (NpcDeepJalRelay.route _ _ _ _ H U X I) as Y. destruct l;exact Y.
Qed.
Lemma event init env s j k l:
 DutTrace.legal init env s (S j) -> StqFastTypeQNoA.rv32im s j ->
 let i:=Slots.slot (env(S j)) in let st:=fst(s j) in let ex:=fst(s(S k)) in
 Priority.event (env j) (env(S j)) st i -> Npc.ctl st i=true ->
 NpcDeepRecord.source s j st i (S k) l ->
 predicted ex l=NpcDeepJalRead.dir st (ftq st i) (lane st i) /\
 destination ex l=NpcDeepJalRead.target st (ftq st i).
Proof.
 intros L N i st ex E C O. pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (FrontRetired.history _ _ _ _ P N) as H.
 pose proof (proj2 (SharedIssue.derive _ _ _ _ P H)) as X.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 pose proof (NpcDeepJalRecOperands.unchanged _ _ _ _ _ _ L E C (or_intror H)
   (FrontRetired.recovered _ _ _ _ i P H) O) as R.
 destruct (PipelineAdjacentControl.issued _ _ _ _ _ _ _ L I E C O X R) as (F&A&_).
 destruct (NpcNextOrigin.source _ _ _ _ _ O) as (K&_&B&_).
 pose proof (WbRobRetained.prefix _ _ _ _ (S k) P ltac:(lia)) as T.
 destruct (latch _ _ _ _ _ T (proj1 (andb_prop _ _ B))) as [Y Z].
 destruct (Stq.on_trace _ _ _ _ (DutEdge.previous _ _ _ _ T)) as (d&G&U).
 destruct (NpcDeepJalRead.read _ _ l G U) as (Q&_&D&M&_).
 rewrite F,A in D. rewrite F in Q,M.
 destruct (preserved _ _ _ _ k _ (lane st i) P ltac:(lia) Q R) as [V W].
 exact (conj (eq_trans Y (eq_trans D V)) (eq_trans Z (eq_trans M W))).
Qed.
Lemma read init env s j i k l : DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j ->
 (i<7)%nat -> let st:=fst(s j) in let ex:=fst(s(S k)) in
 rst st=true -> active st (S i)=true -> Npc.ctl st i=true ->
 NpcDeepRecord.source s j st i (S k) l ->
 predicted ex l=NpcDeepJalRead.dir st (ftq st i) (lane st i) /\
 destination ex l=NpcDeepJalRead.target st (ftq st i).
Proof.
 intros L N I st ex R A C O.
 pose proof (proj1 (PipelineAdjacent.prior _ _ _ _ L i I A)) as X.
 destruct (PipelineExtend.extend _ _ _ _ i L N ltac:(lia) R X) as (e&u&K&M&E&B&D).
 pose proof (event _ _ _ _ k l K M) as H. cbv zeta in H. rewrite B in H.
 specialize (H E). rewrite (proj1 (D j (le_n j))) in H. specialize (H C).
 unfold NpcDeepRecord.source in H.
 rewrite (PipelineAdjacentResolution.same s u j _ ltac:(intros;apply D;lia)) in H.
 pose proof (proj1 (NpcNextOrigin.source _ _ _ _ _ O)) as J.
 rewrite (proj1 (D (S k) ltac:(lia))) in H. exact (H O).
Qed.
Theorem resolved init env s j i : DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j ->
 (i<7)%nat -> let st:=fst(s j) in rst st=true -> active st (S i)=true -> Npc.ctl st i=true ->
 exists k l, (S k<j)%nat /\ NpcDeepRecord.source s j st i (S k) l /\
 let ex:=fst(s(S k)) in
 Npc.target st i=(if taken ex l then (if miss ex l then PipelineAdjacentResolution.actual ex l else destination ex l)
                  else (cur st i+4) mod 2^32) /\
 (miss ex l=false -> predicted ex l=taken ex l) /\
 predicted ex l=NpcDeepJalRead.dir st (ftq st i) (lane st i) /\
 destination ex l=NpcDeepJalRead.target st (ftq st i).
Proof.
 intros L N I st R A C.
 destruct (PipelineAdjacentResolution.resolved _ _ _ _ L N i I R A C) as (k&l&J&O&X&Y).
 exists k,l. exact (conj J (conj O (conj X (conj Y (read _ _ _ _ _ _ _ L N I R A C O))))).
Qed.
End PipelineAdjacentDirection.
