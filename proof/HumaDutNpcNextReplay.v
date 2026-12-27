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
Module NpcNextReplay.
Import NpcNextCapture.
Definition live (env:nat -> State) k := DutTrace.signal (env k) reset_n_id 1 1.
Definition history env (snapshots:nat -> State * State) j old st i :=
  let n := RobPhysical.index old i in
  exists k l r,
    (k < j)%nat /\ nth_error NpcNextTable.table n = Some r /\
    live env k /\ preserved (fst (snapshots k)) r /\
    NpcNextStage.selected (fst (snapshots k)) (Z.of_nat n) l /\
    NpcNextHistory.inputs_match (fst (snapshots k)) l st
      (FetchLine.instruction old i) (prior old i pc pc_in) /\
    forall m, (k<m<j)%nat ->
      live env m /\ NpcNextRead.quiet (fst (snapshots m)) n r.
Definition paths env snapshots j old st i :=
  if CsrIrq.taken old || CsrIrq.synchronous old then IrqPolicy.paths old st i
  else if negb (word old 89879 =? 0) then Redirect.chosen old = NpcNextControl.successor old st i
  else if Npc.ctl old i then history env snapshots j old st i
  else SeqTotal.taken old st i = false /\ word old (Npc.rvc i) = 0.
Lemma retain start env snapshots j n r k :
  DutTrace.legal start env snapshots (S j) -> valid n r -> (n<128)%nat ->
  (k<j)%nat ->
  (forall m, (k<m<j)%nat -> live env m /\ NpcNextRead.quiet (fst (snapshots m)) n r) ->
  diag (fst (snapshots j)) n = diag (fst (snapshots (S k))) n.
Proof.
  intros L V N K Q.
  assert (IH:forall m, (k<m<=j)%nat ->
    diag (fst (snapshots m)) n = diag (fst (snapshots (S k))) n).
  { induction m as [|m H];intro M;[lia|].
    destruct (Nat.eq_dec k m) as [->|A];[reflexivity|].
    destruct (Q m ltac:(lia)) as [R B].
    pose proof (NpcNextHistory.earlier _ _ _ _ (S m) L ltac:(lia)) as T.
    exact (eq_trans (NpcNextRead.hold _ _ _ _ (PrfEdge.running _ _ _ _ T R) V N B) (H ltac:(lia))). }
  apply IH. lia.
Qed.
Lemma capture start env snapshots j i :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let old := fst (snapshots j) in
  Priority.event (env j) (env (S j)) old i ->
  history env snapshots j old st i -> NpcNextHistory.history snapshots j old st i.
Proof.
  intros L st old E (k & l & r & K & D & R & P & W & X & Q).
  destruct (RobPhysical.event _ _ _ _ i L E) as (I & C & _ & A).
  pose proof (proj1 (A i ltac:(lia))) as N.
  destruct (NpcNextTable.lookup _ N) as [r' [D' V]].
  pose proof (eq_trans (eq_sym D) D') as EQ. injection EQ as EQ. subst r'.
  destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
  exists k,l. split;[lia|]. split;[|exact X].
  pose proof (NpcNextHistory.earlier _ _ _ _ (S k) L ltac:(lia)) as T.
  exact (eq_trans (NpcNextRead.target _ _ _ H C I)
    (eq_trans (retain _ _ _ _ _ _ _ L V N K Q)
      (write _ _ _ _ _ (PrfEdge.running _ _ _ _ T R) V P N W))).
Qed.
Theorem reduce start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let old := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) old i ->
  IrqPolicy.arbitration old st -> paths env snapshots j old st i -> IrqPolicy.paths old st i.
Proof.
  intros L st old i E C P. apply (NpcNextHistory.reduce _ _ _ _ L E C).
  change (NpcNextHistory.paths snapshots j old st i). unfold NpcNextHistory.paths. unfold paths in P.
  destruct (CsrIrq.taken old || CsrIrq.synchronous old); [exact P|].
  destruct (negb (word old 89879 =? 0));[exact P|].
  destruct (Npc.ctl old i);[|exact P]. exact (capture _ _ _ _ _ L E P).
Qed.
End NpcNextReplay.
