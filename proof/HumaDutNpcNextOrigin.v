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
From Huma Require Import HumaDutNpcNextReplay HumaDutReadZero HumaDutWbRobRest HumaDutWbRobEdge
 HumaDutWbRobRetained HumaDutWbRobCapture HumaDutWbRobHistory HumaDutRobDoneProgress
 HumaDutSqNextReplay HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutRetire HumaDutInput.
From Huma Require Import HumaDutNpcNextLife HumaDutNpcNextPorts HumaDutNpcNextOther HumaDutNpcNextLowTable.
Module NpcNextOrigin.
Import NpcNextPort.
(* A ROB entry keeps the latest producer of diag_val. Replacement takes
   precedence over every completion. BRU 1 is above BRU 0, and an enabled
   non-BRU writer invalidates an earlier BRU source. *)
Definition writes st s :=
  flag st (ReadZero.id (NpcNextOther.pulse s)) &&
  match NpcNextOther.ctrl s with
  | Some g => flag st (ReadZero.id (NpcNextOther.enable g))
  | None => true
  end.
Definition lower st n :=
  match nth_error NpcNextLowTable.table n with
  | Some p => existsb (writes st) (NpcNextOther.nodes p)
  | None => true
  end.
Fixpoint origin (snapshots:nat -> State * State) j n : option (nat * bool) :=
  match j with
  | O => None
  | S m =>
    let st := fst (snapshots m) in
    if WbRobEdge.replaced st n then None
    else if hit st true (Z.of_nat n) then Some (m,true)
    else if hit st false (Z.of_nat n) then Some (m,false)
    else if lower st n then None else origin snapshots m n
  end.
Lemma idle st n :
  hit st false (Z.of_nat n) = false ->
  hit st true (Z.of_nat n) = false ->
  lower st n = false -> NpcNextPorts.no_update st n.
Proof.
  intros F T Y. refine (conj F (conj T _)).
  unfold lower in Y. destruct (nth_error NpcNextLowTable.table n) as [p|] eqn:D;[|discriminate].
  exists p. split;[reflexivity|].
  apply Forall_forall. intros s I.
  change (writes st s = false). destruct (writes st s) eqn:X;[|reflexivity].
  assert (A:existsb (writes st) (NpcNextOther.nodes p) = true)
    by (apply existsb_exists;exists s;auto).
  congruence.
Qed.
Lemma source snapshots j n k l :
  origin snapshots j n = Some (k,l) ->
  (k<j)%nat /\ WbRobRetained.unallocated snapshots k j n /\
  hit (fst (snapshots k)) l (Z.of_nat n) = true /\
  (l=false -> hit (fst (snapshots k)) true (Z.of_nat n) = false) /\
  (forall m, (k<m<j)%nat -> NpcNextPorts.no_update (fst (snapshots m)) n).
Proof.
  induction j as [|j IH];[discriminate|].
  cbn [origin]. destruct (WbRobEdge.replaced (fst (snapshots j)) n) eqn:A;[discriminate|].
  destruct (hit (fst (snapshots j)) true (Z.of_nat n)) eqn:T.
  - intro E. injection E as -> <-. repeat split;try lia;try discriminate;try assumption.
    + intros m M. replace m with k by lia. exact A.
  - destruct (hit (fst (snapshots j)) false (Z.of_nat n)) eqn:F.
    + intro E. injection E as -> <-. repeat split; try lia;try assumption.
      * intros m M. replace m with k by lia. exact A.
      * intros _. exact T.
    + destruct (lower (fst (snapshots j)) n) eqn:B;[discriminate|].
      intro E. destruct (IH E) as (K & U & W & V & R).
      split;[lia|]. refine (conj _ (conj W (conj V _))).
      * intros m M. destruct (Nat.eq_dec m j) as [->|D];[exact A|apply U;lia].
      * intros m M. destruct (Nat.eq_dec m j) as [->|D];[exact (idle _ _ F T B)|apply R;lia].
Qed.
Definition aligned snapshots j old st i :=
  match origin snapshots j (RobPhysical.index old i) with
  | None => False
  | Some (k,l) =>
    NpcNextHistory.inputs_match (fst (snapshots k)) l st
      (FetchLine.instruction old i) (prior old i pc pc_in)
  end.
Definition paths snapshots j old st i :=
  if CsrIrq.taken old || CsrIrq.synchronous old then IrqPolicy.paths old st i
  else if negb (word old 89879 =? 0) then Redirect.chosen old = NpcNextControl.successor old st i
  else if Npc.ctl old i then aligned snapshots j old st i
  else SeqTotal.taken old st i = false /\ word old (Npc.rvc i) = 0.
Lemma recover start env snapshots j i :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let old := fst (snapshots j) in
  Priority.event (env j) (env (S j)) old i -> Npc.ctl old i = true ->
  aligned snapshots j old st i -> NpcNextPorts.history env snapshots j old st i.
Proof.
  intros L st old E C X. unfold aligned in X.
  destruct (origin snapshots j (RobPhysical.index old i)) as [[k l]|] eqn:O;[|contradiction].
  destruct (source _ _ _ _ _ O) as [K [U [B [W Q]]]].
  pose proof (NpcNextLife.active _ _ _ _ _ _ L E C U) as R.
  destruct (RobProgress.event _ _ _ _ _ L E) as [[[_ [_ [_ A]]] _] _].
  pose proof (proj1 (A i ltac:(lia))) as N.
  destruct (NpcNextTable.lookup _ N) as [r [D V]].
  exists k,l,r.
  pose proof (fun m H => NpcNextLife.preserved _ _ _ N D (U m H)) as P.
  refine (conj K (conj D (conj (R k ltac:(lia)) (conj (P k ltac:(lia))
    (conj B (conj W (conj X _))))))).
  intros m M. exact (conj (R m ltac:(lia)) (conj (P m ltac:(lia)) (Q m M))).
Qed.
Theorem reduce start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let old := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) old i ->
  IrqPolicy.arbitration old st -> paths snapshots j old st i -> IrqPolicy.paths old st i.
Proof.
  intros L st old i E C P. apply (NpcNextPorts.reduce _ _ _ _ L E C).
  change (NpcNextPorts.paths env snapshots j old st i). unfold NpcNextPorts.paths. unfold paths in P.
  destruct (CsrIrq.taken old || CsrIrq.synchronous old); [exact P|].
  destruct (negb (word old 89879 =? 0));[exact P|].
  destruct (Npc.ctl old i) eqn:K;[|exact P]. exact (recover _ _ _ _ _ L E K P).
Qed.
End NpcNextOrigin.
