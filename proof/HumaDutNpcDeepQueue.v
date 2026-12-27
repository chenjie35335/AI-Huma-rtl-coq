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
Module NpcDeepQueue.
Import NpcDeepDecision NpcDeepRecord Capture.
Definition decoded env snapshots j i :=
  fst (fst (MatchRobPath.read snapshots (MatchRobPath.retired env snapshots j i))).
Definition aligned env snapshots j old st i :=
  let n:=RobPhysical.index old i in
  NpcNextPending.isolated snapshots j n /\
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
Lemma fetched : CsrIrq.taken old=false -> CsrIrq.synchronous old=false ->
  decoded env snapshots j i = FetchLine.instruction old i.
Proof.
  intros T S0. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  assert (C:CsrIrq.arbitration old st) by
    exact (conj (proj2 (IrqExact.presence_iff _ _ _ _ i L E) (proj1 A)) (proj2 A)).
  pose proof (RdStep.accepted d st old H (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) C T S0) as B.
  pose proof (I T (or_intror B)) as X.
  change (NoWrite.insn old i = FetchLine.instruction old i) in X.
  unfold decoded. rewrite <- (MatchRobPath.exact_word _ _ _ _ i (DutEdge.previous _ _ _ _ L)), <- X.
  unfold old. destruct j as [|j0].
  - destruct L as (m & ins & outs & rows & _ & _ & _ & _ & _ & G & _).
    discriminate (Retire.unique _ _ _ _ _ (proj1 (proj2 E)) G).
  - symmetry. exact (MatchReplay.exact_word _ _ _ _ i (DutEdge.previous _ _ _ _ L)
      (proj1 (Slots.on_trace _ _ _ _ L))).
Qed.
Lemma regular : CsrIrq.taken old=false -> CsrIrq.synchronous old=false -> Npc.ctl old i=true ->
  aligned env snapshots j old st i -> Npc.target old i = NpcNextControl.successor old st i.
Proof.
  intros T S0 C [U X].
  destruct (NpcNextPending.present _ _ _ _ _ L E T C U) as [t [l O]].
  destruct (NpcDeepRecord.positive _ _ _ _ _ _ _ L E C O) as [J K].
  destruct t as [|k];[lia|].
  destruct (NpcDeepRecord.retired _ _ _ _ _ _ _ L E C O) as (B & Tag & V & F & R).
  pose proof (X k l O B Tag) as D. rewrite (fetched T S0) in D.
  exact (eq_trans R (NpcDeepDecision.refine _ _ _ _ _ _ V F D)).
Qed.
Lemma wider : CsrIrq.taken old=false -> CsrIrq.synchronous old=false -> Npc.ctl old i=true ->
  NpcNextProducer.aligned snapshots j old st i -> aligned env snapshots j old st i.
Proof.
  intros T S0 C [U X]. split;[exact U|].
  intros k l O _ _. rewrite (fetched T S0).
  destruct (NpcDeepRecord.retired _ _ _ _ _ _ _ L E C O) as (_ & _ & _ & F & _).
  exact (NpcDeepDecision.relaxed _ _ _ _ _ _ F (X _ _ O)).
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
End NpcDeepQueue.
