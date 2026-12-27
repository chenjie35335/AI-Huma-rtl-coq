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
From Huma Require Import HumaDutNpcNextExpect HumaDutWbRobMask HumaDutWbRobKeep
 HumaDutWbRobStep HumaDutWbRobPending HumaDutRobDoneIndex.
From Huma Require Import HumaDutNpcNextOrigin HumaDutNpcNextCarry HumaDutNpcNextLife
 HumaDutNpcNextLowTable HumaDutNpcNextOther HumaDutNpcNextPorts HumaDutWbRobLine.
From Huma Require Import HumaDutNpcNextGates HumaDutNpcNextDispatch HumaDutSqNextEntries
 HumaDutSqNextFields HumaDutSqNextGeneration HumaDutSqNextUpdate HumaDutSqNextReplay HumaDutStqWrite.
From Huma Require Import HumaDutNpcNextPending HumaDutPclenNext HumaDutPclenHold.
Module NpcNextProducer.
Import NpcNextPending NpcNextOrigin.
(* For retirement, the only exclusion on competing completions is a lower
   writer after the last matching BRU of this generation. In particular,
   earlier writes and simultaneous lower-priority hits are allowed. *)
Lemma isolated_after snapshots j n k l :
  origin snapshots j n = Some (k,l) -> isolated snapshots j n.
Proof.
  intro O. destruct (source _ _ _ _ _ O) as [K [_ [H [_ W]]]].
  intros m M U A. destruct (Nat.le_gt_cases m k) as [B|B].
  - destruct (A k ltac:(lia)) as [T F]. assert (Q:NpcNextPort.hit (fst (snapshots k)) l (Z.of_nat n) = false) by (destruct l;[exact T|exact F]). pose proof (eq_trans (eq_sym H) Q) as X. discriminate.
  - destruct (W m ltac:(lia)) as (_ & _ & p & P & Q).
    unfold lower. rewrite P.
    destruct (existsb (writes (fst (snapshots m))) (NpcNextOther.nodes p)) eqn:R;[|exact R].
    apply existsb_exists in R as (s & I & T).
    pose proof (proj1 (Forall_forall _ _) Q s I) as D.
    change (writes (fst (snapshots m)) s = false) in D. congruence.
Qed.
Definition aligned snapshots j old st i :=
  let n := RobPhysical.index old i in
  isolated snapshots j n /\
  forall k l, origin snapshots j n = Some (k,l) ->
    NpcNextHistory.inputs_match (fst (snapshots k)) l st
      (FetchLine.instruction old i) (prior old i pc pc_in).
Theorem equivalent start env snapshots j i :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  Priority.event (env j) (env (S j)) old i ->
  CsrIrq.taken old = false -> Npc.ctl old i = true ->
  (aligned snapshots j old st i <-> NpcNextOrigin.aligned snapshots j old st i).
Proof.
  intros L old st E I C. unfold aligned,NpcNextOrigin.aligned. split.
  - intros [A X]. destruct (present _ _ _ _ _ L E I C A) as [k [l O]].
    change (origin snapshots j (RobPhysical.index old i) = Some (k,l)) in O.
    rewrite O. exact (X _ _ O).
  - destruct (origin snapshots j (RobPhysical.index old i)) as [[k l]|] eqn:O;[|contradiction].
    intro X. split;[exact (isolated_after _ _ _ _ _ O)|].
    intros k' l' P. injection P as <- <-. exact X.
Qed.
Definition paths snapshots j old st i :=
  if CsrIrq.taken old || CsrIrq.synchronous old then IrqPolicy.paths old st i
  else if negb (word old 89879 =? 0) then Redirect.chosen old = NpcNextControl.successor old st i
  else if Npc.ctl old i then aligned snapshots j old st i
  else SeqTotal.taken old st i = false /\ PclenHold.source snapshots j i.
Theorem reduce start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let old := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) old i ->
  IrqPolicy.arbitration old st -> paths snapshots j old st i -> IrqPolicy.paths old st i.
Proof.
  intros L st old i E C P. apply (PclenNext.reduce _ _ _ _ L E C).
  change (PclenNext.paths snapshots j old st i). unfold PclenNext.paths. unfold paths in P.
  destruct (CsrIrq.taken old || CsrIrq.synchronous old) eqn:Q;[exact P|].
  destruct (negb (word old 89879 =? 0));[exact P|].
  destruct (Npc.ctl old i) eqn:K;[|exact P].
  exact (proj1 (equivalent _ _ _ _ _ L E (proj1 (proj1 (orb_false_iff _ _) Q)) K) P).
Qed.
End NpcNextProducer.
