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
Module NpcDeepExposed.
Import NpcDeepQueue NpcDeepDecision NpcDeepRecord Capture.
Definition isolated snapshots j n :=
  forall m, (m<j)%nat -> WbRobRetained.unallocated snapshots m j n ->
  (forall p, (m<=p<j)%nat -> NpcNextPending.misses (fst (snapshots p)) n) ->
  match NpcNextOrigin.origin snapshots m n with
  | Some _ => NpcDeepPulse.residual (fst (snapshots m)) n = false
  | None => NpcDeepProtect.store_silent (fst (snapshots m)) n
  end.
Lemma sufficient seed env snapshots j i :
  DutTrace.legal seed env snapshots (S j) ->
  let old:=fst (snapshots j) in let n:=RobPhysical.index old i in
  Priority.event (env j) (env (S j)) old i -> Npc.ctl old i=true ->
  isolated snapshots j n -> NpcDeepProtect.protected snapshots j n.
Proof.
  intros L old n E C P m M U W.
  destruct m as [|m].
  - pose proof (NpcNextLife.active _ _ _ _ _ _ L E C U 0%nat ltac:(lia)) as Z0.
    destruct L as (q & ins & outs & rows & _ & _ & _ & _ & _ & R & _).
    discriminate (Retire.unique _ _ _ _ _ Z0 R).
  - pose proof (P _ M U W) as D. destruct (NpcNextOrigin.origin snapshots (S m) n);[|exact D].
    rewrite (NpcDeepQuiet.lower_exact _ _ _ _ (NpcNextHistory.earlier _ _ _ _ (S m) L ltac:(lia))).
    exact D.
Qed.
Definition aligned env snapshots j old st i :=
  let n:=RobPhysical.index old i in
  isolated snapshots j n /\
  forall k l, source snapshots j old i (S k) l ->
    flag (fst (snapshots k)) (RobExecute.issued l) = true ->
    RobIssueData.source (fst (snapshots k)) l = RobProgress.address old (Z.of_nat i) ->
    agrees (fst (snapshots k)) l st (decoded env snapshots j i) (prior old i pc pc_in).
Definition paths env snapshots j old st i :=
  if CsrIrq.taken old || CsrIrq.synchronous old then IrqPolicy.paths old st i
  else if negb (word old 89879 =? 0) then Redirect.chosen old = NpcNextControl.successor old st i
  else if Npc.ctl old i then aligned env snapshots j old st i
  else PclenQueue.regular env snapshots j st i /\ PclenSharedNext.fallback env snapshots j i.
Section Run.
Variables (seed:State) (env:nat->State) (snapshots:nat->IFF) (j:nat).
Hypothesis L:DutTrace.legal seed env snapshots (S j).
Let old:=fst (snapshots j).
Let st:=fst (snapshots (S j)).
Let i:=Slots.slot (env (S j)).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis A:IrqPolicy.arbitration old st.
Hypothesis I:CsrIrq.taken old = false -> PhysicalChecker.matching old st i.
Lemma regular : CsrIrq.taken old=false -> CsrIrq.synchronous old=false -> Npc.ctl old i=true ->
  aligned env snapshots j old st i -> Npc.target old i = NpcNextControl.successor old st i.
Proof.
  intros T S0 C [U X].
  destruct (NpcDeepProtect.present _ _ _ _ _ L E T C (sufficient _ _ _ _ _ L E C U)) as [t [l O]].
  destruct (NpcDeepRecord.positive _ _ _ _ _ _ _ L E C O) as [J K].
  destruct t as [|k];[lia|].
  destruct (NpcDeepRecord.retired _ _ _ _ _ _ _ L E C O) as (B & Tag & V & F & R).
  pose proof (X k l O B Tag) as D. unfold i in D. rewrite (NpcDeepQueue.fetched _ _ _ _ L E A I T S0) in D.
  exact (eq_trans R (NpcDeepDecision.refine _ _ _ _ _ _ V F D)).
Qed.
End Run.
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
  destruct (CsrIrq.taken old || CsrIrq.synchronous old) eqn:Q.
  - unfold paths in P. now rewrite Q in P.
  - destruct (negb (word old 89879 =? 0)) eqn:B.
    + apply (PclenQueue.reduce _ _ _ _ L E A R I M).
      change (PclenQueue.paths env snapshots j old st i). unfold PclenQueue.paths. unfold paths in P.
      now rewrite Q,B in *.
    + destruct (Npc.ctl old i) eqn:C.
      * apply (NpcNextControl.reduce _ _ _ _ L E A).
        change (NpcNextControl.paths old st i). unfold NpcNextControl.paths. unfold paths in P.
        rewrite Q,B,C in P |- *. apply orb_false_iff in Q as [T S0].
        exact (regular _ _ _ _ L E A I T S0 C P).
      * apply (PclenQueue.reduce _ _ _ _ L E A R I M).
        change (PclenQueue.paths env snapshots j old st i). unfold PclenQueue.paths. unfold paths in P.
        now rewrite Q,B,C in P |- *.
Qed.
End NpcDeepExposed.
