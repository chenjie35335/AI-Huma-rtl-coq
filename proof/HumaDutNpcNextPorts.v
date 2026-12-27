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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutSeqFetch HumaDutFetchLine.
From Huma Require Import HumaDutSeqCompare.
From Huma Require Import HumaDutSeqBranches HumaDutSeqFault HumaDutReadTree.
From Huma Require Import HumaDutSeqTotal HumaDutUValue.
Import SeqCompare.
From Huma Require Import HumaDutNpcNextMux HumaDutIrqPolicy HumaDutIrqExact
 HumaDutCsrIrq HumaDutLdStep HumaDutRdStep HumaDutRedirect HumaDutDirectTrap
 HumaDutRedirectStep.
From Huma Require Import HumaDutNpcNextImm HumaDutNpcNextField HumaDutNpcNextStep.
From Huma Require Import HumaDutNpcNextControl HumaDutNpcNextBru HumaDutNpcNextCond HumaDutStq.
From Huma Require Import HumaDutNpcNextHistory HumaDutNpcNextRead HumaDutNpcNextTable
  HumaDutNpcNextPacket HumaDutNpcNextPort HumaDutNpcNextStage HumaDutNpcNextCapture
  HumaDutPrfEdge HumaDutRobDonePhysical.
From Huma Require Import HumaDutNpcNextReplay HumaDutNpcNextOther HumaDutNpcNextLowTable HumaDutReadZero.
Module NpcNextPorts.
Import NpcNextCapture.
Definition after_stage (p:NpcNextOther.row) := ReadZero.id (NpcNextOther.result p).
Definition before_stage (r:entry) := ReadZero.id (NpcNextStage.low (branches r)).
Lemma tables :
  List.map after_stage NpcNextLowTable.table = List.map before_stage NpcNextTable.table.
Proof. vm_compute. reflexivity. Qed.
Definition no_update st n :=
  NpcNextPort.hit st false (Z.of_nat n) = false /\
  NpcNextPort.hit st true (Z.of_nat n) = false /\
  exists p, nth_error NpcNextLowTable.table n = Some p /\
    Forall (NpcNextOther.blocked st) (NpcNextOther.nodes p).
Lemma quiet d st n r :
  observed d st -> routed d st -> (n<128)%nat ->
  nth_error NpcNextTable.table n = Some r ->
  preserved st r -> no_update st n -> NpcNextRead.quiet st n r.
Proof.
  intros H U N D P (F & T & p & E & Q).
  refine (conj P (conj F (conj T _))).
  destruct (NpcNextLowTable.lookup _ N) as [p' [E' V]].
  rewrite E in E'. injection E' as <-.
  pose proof (f_equal (fun xs => nth_error xs n) tables) as R.
  cbn beta in R. rewrite !nth_error_map,E,D in R. cbn [option_map] in R. injection R as R.
  change (word st (before_stage r) = diag st n).
  rewrite <- R. exact (NpcNextOther.same d st n p H U V Q).
Qed.
Lemma decoded issue l st ins pc :
  NpcNextHistory.inputs_match issue l st ins pc -> NpcNextPort.control issue l.
Proof.
  unfold NpcNextHistory.inputs_match,NpcNextPort.control.
  destruct (NpcNextField.br ins); [tauto|]. destruct (103 =? LoadHistory.key ins);tauto.
Qed.
Definition history env (snapshots:nat -> State * State) j old st i :=
  let n := RobPhysical.index old i in
  exists k l r,
    (k < j)%nat /\ nth_error NpcNextTable.table n = Some r /\
    NpcNextReplay.live env k /\ preserved (fst (snapshots k)) r /\
    NpcNextPort.hit (fst (snapshots k)) l (Z.of_nat n) = true /\
    (l = false -> NpcNextPort.hit (fst (snapshots k)) true (Z.of_nat n) = false) /\
    NpcNextHistory.inputs_match (fst (snapshots k)) l st
      (FetchLine.instruction old i) (prior old i pc pc_in) /\
    forall m, (k<m<j)%nat ->
      NpcNextReplay.live env m /\ preserved (fst (snapshots m)) r /\
      no_update (fst (snapshots m)) n.
Definition paths env snapshots j old st i :=
  if CsrIrq.taken old || CsrIrq.synchronous old then IrqPolicy.paths old st i
  else if negb (word old 89879 =? 0) then Redirect.chosen old = NpcNextControl.successor old st i
  else if Npc.ctl old i then history env snapshots j old st i
  else SeqTotal.taken old st i = false /\ word old (Npc.rvc i) = 0.
Theorem reduce start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let old := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) old i ->
  IrqPolicy.arbitration old st -> paths env snapshots j old st i -> IrqPolicy.paths old st i.
Proof.
  intros L st old i E C P. apply (NpcNextReplay.reduce _ _ _ _ L E C).
  change (NpcNextReplay.paths env snapshots j old st i). unfold NpcNextReplay.paths. unfold paths in P.
  destruct (CsrIrq.taken old || CsrIrq.synchronous old); [exact P|].
  destruct (negb (word old 89879 =? 0));[exact P|].
  destruct (Npc.ctl old i);[|exact P].
  destruct P as (k & l & r & K & D & R & A & B & W & X & Q).
  exists k,l,r. refine (conj K (conj D (conj R (conj A (conj
    (conj B (conj (decoded _ _ _ _ _ X) W)) (conj X _)))))).
  intros m M. destruct (Q m M) as [Z0 [Y V]]. split;[exact Z0|].
  destruct (Stq.on_trace _ _ _ _ (NpcNextHistory.earlier _ _ _ _ m L ltac:(lia))) as (d & H & U).
  destruct (RobPhysical.event _ _ _ _ i L E) as (_ & _ & _ & G).
  exact (quiet _ _ _ _ H U (proj1 (G i ltac:(lia))) D Y V).
Qed.
End NpcNextPorts.
