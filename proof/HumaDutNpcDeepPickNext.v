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
Module NpcDeepPickNext.
Import NpcDeepRecord NpcDeepQueue NpcDeepDecision NpcDeepRelay NpcDeepAgree NpcDeepRob.
(* Only the physical routing selectors, FTQ lifetime and operand choices
   remain.  No branch classification, immediate, funct3 or tag comparison
   is assumed between the retirement record and the BRU issue packet. *)
Definition route env snapshots j i k l st :=
 let issued:=fst (snapshots k) in let x0:=NpcDeepQueue.decoded env snapshots j i in
 let old:=fst (snapshots j) in let z:=packet snapshots j i in let ty:=StqFastTypeLink.kind z in
 let retained:=NpcDeepStable.retained snapshots k j (MatchFtqRead.ftq old i) in
 (forall t m, NpcDeepIqLatest.route snapshots j (RobPhysical.index old i) t m ->
   (m<8)%nat -> NpcDeepPickAssignment.path snapshots t m k l) /\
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
  route env snapshots j i k l st -> NpcDeepSrcNext.route env snapshots j i k l st.
Proof.
 intros L I old E C O [D R].
 pose proof (proj2 (positive _ _ _ _ _ _ _ L E C O)) as K.
 pose proof (proj1 (proj2 (decoded _ _ _ _ _ L I E C))) as Y.
 set (z:=packet snapshots j i) in *.
 change (NpcDeepInverse.branch (Npc.ty old i)=true) in C.
 fold old in Y. rewrite Y in C. assert (NZ:z<>0) by (intro Z;rewrite Z in C;discriminate C).
 destruct (NpcDeepIqLatest.newest snapshots j (RobPhysical.index old i) NZ)
   as (t&m&W&B&Z&P).
 change (z=word (fst (snapshots t)) (MatchDecodeBus.in_key m)) in Z.
 unfold NpcDeepSrcNext.route. split;[|exact R].
 intros t' m' W' B'. fold old in W'.
 assert (T:t=t') by exact (WbRobLatest.unique _ _ _ _ _ (proj1 W) (proj1 W')).
 subst t'.
 pose proof (proj2 W) as H. pose proof (proj2 W') as G. rewrite H in G. injection G as G.
 apply (f_equal MatchRobPath.index) in G.
 rewrite (NpcDeepPickAssignment.table _ B),(NpcDeepPickAssignment.table _ B') in G. subst m'.
 destruct (RobPhysical.event _ _ _ _ _ L E) as (_ & V & _).
 assert (N:(RobPhysical.index old i<128)%nat) by exact (proj1 (RobPort.coordinates _ _ V I)).
 apply (NpcDeepPickAssignment.recover start env snapshots j (RobPhysical.index old i) t m k l (DutEdge.previous _ _ _ _ L) N ltac:(lia) B W).
 - rewrite Z in C. exact C.
 - exact (D t m W B).
Qed.
Definition aligned env snapshots j old st i :=
  let n:=RobPhysical.index old i in
  NpcDeepExposed.isolated snapshots j n /\
  valid (Npc.ty old i) (NpcDeepQueue.decoded env snapshots j i) /\
  forall k l, source snapshots j old i (S k) l ->
    flag (fst (snapshots k)) (RobExecute.issued l) = true ->
    RobIssueData.source (fst (snapshots k)) l = RobProgress.address old (Z.of_nat i) ->
    route env snapshots j i k l st.
Definition paths env snapshots j old st i :=
  if CsrIrq.taken old || CsrIrq.synchronous old then IrqPolicy.paths old st i
  else if negb (word old 89879 =? 0) then Redirect.chosen old = NpcNextControl.successor old st i
  else if Npc.ctl old i then aligned env snapshots j old st i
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
  apply (NpcDeepSrcNext.reduce _ _ _ _ L E A R I M).
  change (NpcDeepSrcNext.paths env snapshots j old st i).
  unfold paths in P. unfold NpcDeepSrcNext.paths.
  destruct (CsrIrq.taken old || CsrIrq.synchronous old);[exact P|].
  destruct (negb (word old 89879 =? 0));[exact P|].
  destruct (Npc.ctl old i) eqn:C;[|exact P].
  destruct P as (U & V & D). split;[exact U|]. split;[exact V|]. intros k l O B Tag.
  exact (linked _ _ _ _ _ _ _ _ L (proj1 (Slots.on_trace _ _ _ _ L)) E C O (D _ _ O B Tag)).
Qed.


End NpcDeepPickNext.
