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
Module NpcDeepJointNext.
Import NpcDeepRecord NpcDeepQueue NpcDeepDecision NpcDeepRelay NpcDeepAgree NpcDeepRob.
Definition context env s j := NpcDeepJointAlive.windows env s j /\
 (forall p,(p<j)%nat -> NpcDeepJointLaunch.repair s p).
Theorem shared init env s j :
 DutTrace.legal init env s j -> RobHistory.redirects env s j ->
 StqFastTypeQPlain.no_atomic s j -> StqFastTypeQRProof.local env s j ->
 (forall p,(p<j)%nat -> NpcDeepJointLaunch.repair s p) ->
 context env s j.
Proof.
 intros L D N A R. exact (conj (proj2 (StqFastTypeQRProof.maintained _ _ _ _ L D N A)) R).
Qed.
Definition route env snapshots j i k l st :=
 let issued:=fst (snapshots k) in let x0:=NpcDeepQueue.decoded env snapshots j i in
 let old:=fst (snapshots j) in let z:=packet snapshots j i in let ty:=StqFastTypeLink.kind z in
 let retained:=NpcDeepStable.retained snapshots k j (MatchFtqRead.ftq old i) in
 if ty=?4 then
   let f:=StqWrite.cut z 97 3 in
   retained /\
   test f (x issued l) (y issued l)=test f (SeqCompare.a st) (SeqCompare.b st) /\
   (SeqTotal.redirect st x0=false -> PclenSharedNext.fallback env snapshots j i)
 else if ty=?2 then
   x issued l=SeqCompare.a st
 else retained.
Lemma linked start env snapshots j i k l st :
  DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
  let old:=fst (snapshots j) in
  Priority.event (env j) (env (S j)) old i -> Npc.ctl old i=true ->
  source snapshots j old i (S k) l ->
  context env snapshots j -> route env snapshots j i k l st -> NpcDeepPickNext.route env snapshots j i k l st.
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
 split;[|exact R].
 intros u v P B.
 destruct (NpcDeepPickUnique.unique _ _ _ _ _ _ _ (conj P B) W) as [-> ->]. exact D.
Qed.
Definition aligned env snapshots j old st i :=
  let n:=RobPhysical.index old i in
  context env snapshots j /\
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
  apply (NpcDeepPickNext.reduce _ _ _ _ L E A R I M).
  change (NpcDeepPickNext.paths env snapshots j old st i).
  unfold paths in P. unfold NpcDeepPickNext.paths.
  destruct (CsrIrq.taken old || CsrIrq.synchronous old);[exact P|].
  destruct (negb (word old 89879 =? 0));[exact P|].
  destruct (Npc.ctl old i) eqn:C;[|exact P].
  destruct P as [(H & U & V & D)|P].
  2:{ destruct P as (U & V & D). split;[exact U|]. split;[exact V|]. intros k l O B Tag.
      exact (NpcDeepEpochNext.linked _ _ _ _ _ _ _ _ L (proj1 (Slots.on_trace _ _ _ _ L)) E C O (D _ _ O B Tag)). }
  split;[exact (NpcDeepJointIsolation.isolated _ _ _ _ _ L E C (proj1 H) U)|]. split;[exact V|]. intros k l O B Tag.
  exact (linked _ _ _ _ _ _ _ _ L (proj1 (Slots.on_trace _ _ _ _ L)) E C O H (D _ _ O B Tag)).
Qed.






End NpcDeepJointNext.
