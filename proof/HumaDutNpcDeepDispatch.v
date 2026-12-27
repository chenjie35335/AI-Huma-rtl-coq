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
Module NpcDeepDispatch.
Import NpcDeepRecord NpcDeepQueue NpcDeepDecision NpcDeepRelay NpcDeepAgree NpcDeepRob.
(* Compare against payload fields from the same physical dispatch. Only the
   reserved funct3 encodings and the issue path remain to be checked. *)
Definition route env snapshots j i k l st :=
 let issued:=fst (snapshots k) in let x0:=NpcDeepQueue.decoded env snapshots j i in
 let z:=packet snapshots j i in let ty:=StqFastTypeLink.kind z in
 let off:=imm issued l=StqWrite.cut z 58 32 in
 is_branch issued l=(ty=?4) /\
 if ty=?4 then
   let f:=StqWrite.cut z 97 3 in
   func issued l=f /\ pointer snapshots k l j i /\
   test f (x issued l) (y issued l)=test f (SeqCompare.a st) (SeqCompare.b st) /\
   (if SeqTotal.redirect st x0 then off else PclenSharedNext.fallback env snapshots j i)
 else if ty=?2 then
   src issued l=true /\ x issued l=SeqCompare.a st /\ off
 else src issued l=false /\ pointer snapshots k l j i /\ off.
Lemma from_packet start env snapshots j i k l st :
  DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
  let old:=fst (snapshots j) in let ins:=NpcDeepQueue.decoded env snapshots j i in
  Priority.event (env j) (env (S j)) old i -> Npc.ctl old i=true ->
  valid (Npc.ty old i) ins -> route env snapshots j i k l st ->
  from_ftq env snapshots j i k l st ins.
Proof.
  intros L I old ins E C A R.
  destruct (NpcDeepRob.decoded _ _ _ _ _ L I E C) as (_ & T & K & W & D & F). fold old ins in T,K,W,D,F.
  destruct (classify _ _ K W A) as (B & Y & J & M).
  unfold from_ftq. rewrite <- B,<- Y,<- J,M.
  unfold route in R. fold ins in R. unfold MatchExtract.cut in D,F. rewrite <- T,D in R.
  destruct (Npc.ty old i=?4) eqn:H.
  - assert (U:ins mod 128=99).
    { rewrite W in H. destruct K as [K|[K|K]];rewrite K in H;first [exact K|discriminate]. }
    rewrite (F U) in R. exact R.
  - destruct (Npc.ty old i=?2) eqn:Q;[exact R|].
    unfold Npc.ctl in C. rewrite H,Q in C. destruct (Npc.ty old i=?1);[|discriminate].
    exact (conj (proj1 R) (conj eq_refl (proj2 R))).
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
  apply (NpcDeepFtq.reduce _ _ _ _ L E A R I M).
  change (NpcDeepFtq.paths env snapshots j old st i).
  unfold paths in P. unfold NpcDeepFtq.paths.
  destruct (CsrIrq.taken old || CsrIrq.synchronous old);[exact P|].
  destruct (negb (word old 89879 =? 0));[exact P|].
  destruct (Npc.ctl old i) eqn:C;[|exact P].
  destruct P as (U & V & D). split;[exact U|]. intros k l O B Tag.
  exact (from_packet _ _ _ _ _ _ _ _ L (proj1 (Slots.on_trace _ _ _ _ L)) E C V (D _ _ O B Tag)).
Qed.
End NpcDeepDispatch.
