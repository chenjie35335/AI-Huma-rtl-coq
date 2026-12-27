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
Module NpcNextHistory.
Import NpcNextBru.
(* Link a retired ROB field to the issuing BRU. The not-taken branch
   ignores its immediate. JALR does not need a matching issue PC. *)
Definition code k := if 28771 =? k then 7 else if 24675 =? k then 6 else
  if 20579 =? k then 5 else if 16483 =? k then 4 else if 4195 =? k then 1 else 0.
Definition inputs_match issue l st ins p :=
  let k := LoadHistory.key ins in
  let offset := imm issue l = NpcNextImm.immediate ins in
  if NpcNextField.br ins then
    op issue l = 2 /\ func issue l = code k /\ x issue l = SeqCompare.a st /\
    y issue l = SeqCompare.b st /\ addr issue l = p /\
    (if SeqTotal.redirect st ins then offset else short issue l = false)
  else if 103 =? k then
    op issue l = 0 /\ src issue l = true /\ x issue l = SeqCompare.a st /\ offset
  else
    (111 =? LoadHistory.opcode ins) = true /\
    op issue l = 0 /\ src issue l = false /\ addr issue l = p /\ offset.
Lemma ge x y : Z.geb x y = negb (x <? y).
Proof.
  destruct (Z.geb x y) eqn:E, (x <? y) eqn:F;try reflexivity;
  [apply Z.geb_le in E; apply Z.ltb_lt in F|rewrite Z.geb_leb in E;apply Z.leb_gt in E;apply Z.ltb_ge in F]; lia.
Qed.
Lemma branch st ins :
  NpcNextField.br ins = true ->
  (0x30200073 =? ins) = false /\ (0x10200073 =? ins) = false /\
  (103 =? LoadHistory.key ins) = false /\
  SeqTotal.redirect st ins =
    NpcNextCond.condition (code (LoadHistory.key ins)) (SeqCompare.a st) (SeqCompare.b st).
Proof.
  intro B.
  assert (M:(0x30200073 =? ins) = false) by
    (apply Z.eqb_neq;intro E;subst ins;discriminate B).
  assert (S:(0x10200073 =? ins) = false) by
    (apply Z.eqb_neq;intro E;subst ins;discriminate B).
  refine (conj M (conj S _)). unfold SeqTotal.redirect. rewrite M,S.
  unfold NpcNextField.br in B. rewrite !ge.
  revert B. generalize (LoadHistory.key ins). intros k B.
  repeat rewrite Bool.orb_true_iff in B.
  destruct B as [B|[B|[B|[B|[B|B]]]]];apply Z.eqb_eq in B;subst k;split;reflexivity.
Qed.
Lemma same issue l st ins p :
  inputs_match issue l st ins p ->
  result issue l = if SeqTotal.redirect st ins
    then NpcNextControl.target st ins p else (p+4) mod 2^32.
Proof.
  unfold inputs_match,result,NpcNextControl.target.
  destruct (NpcNextField.br ins) eqn:B.
  - intros (O&F&X&Y&A&T).
    destruct (branch st ins B) as (M&S&K&D).
    rewrite M,S,K,O,F,X,Y,A,<- D.
    destruct (SeqTotal.redirect st ins);cbn [orb andb Z.eqb];rewrite T;[rewrite Z.add_comm|];reflexivity.
  - destruct (103 =? LoadHistory.key ins) eqn:J.
    + intros (O&R&X&T).
      assert (M:(0x30200073 =? ins) = false) by
        (apply Z.eqb_neq;intro E;subst ins;discriminate J).
      assert (S:(0x10200073 =? ins) = false) by
        (apply Z.eqb_neq;intro E;subst ins;discriminate J).
      unfold SeqTotal.redirect. rewrite M,S,O,R,X,T.
      apply Z.eqb_eq in J. rewrite <- J. reflexivity.
    + intros (K&O&R&A&T).
      assert (M:(0x30200073 =? ins) = false) by
        (apply Z.eqb_neq;intro E;subst ins;discriminate K).
      assert (S:(0x10200073 =? ins) = false) by
        (apply Z.eqb_neq;intro E;subst ins;discriminate K).
      unfold SeqTotal.redirect. rewrite M,S,J,K,O,R,A,T.
      unfold NpcNextField.br in B.
      repeat rewrite Bool.orb_false_iff in B.
      destruct B as (B7&B6&B5&B4&B1&B0).
      rewrite B7,B6,B5,B4,B1,B0,(Z.add_comm p (NpcNextImm.immediate ins)). reflexivity.
Qed.
Definition history (snapshots:nat -> State * State) j old st i :=
  exists k l, (k <= j)%nat /\ Npc.target old i = diag (fst (snapshots k)) l /\
    inputs_match (fst (snapshots k)) l st (FetchLine.instruction old i) (prior old i pc pc_in).
Definition paths snapshots j old st i :=
  if CsrIrq.taken old || CsrIrq.synchronous old then IrqPolicy.paths old st i
  else if negb (word old 89879 =? 0) then Redirect.chosen old = NpcNextControl.successor old st i
  else if Npc.ctl old i then history snapshots j old st i
  else SeqTotal.taken old st i = false /\ word old (Npc.rvc i) = 0.
Lemma earlier start env snapshots j k :
  DutTrace.legal start env snapshots (S j) -> (k <= j)%nat ->
  DutTrace.legal start env snapshots k.
Proof.
  intros (m & ins & outs & rows & M & I & O & R & A & B & L) T.
  exists m,ins,outs,rows. refine (conj M (conj I (conj O (conj R (conj A (conj B _)))))).
  intros n N. apply L. lia.
Qed.
Theorem reduce start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let old := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) old i ->
  IrqPolicy.arbitration old st -> paths snapshots j old st i -> IrqPolicy.paths old st i.
Proof.
  intros L st old i E C P. apply (NpcNextControl.reduce _ _ _ _ L E C).
  change (NpcNextControl.paths old st i). unfold NpcNextControl.paths. unfold paths in P.
  destruct (CsrIrq.taken old || CsrIrq.synchronous old); [exact P|].
  destruct (negb (word old 89879 =? 0));[exact P|].
  destruct (Npc.ctl old i);[|exact P].
  destruct P as (k & l & T & R & X).
  destruct (Stq.on_trace _ _ _ _ (earlier _ _ _ _ _ L T)) as (d & H & U).
  exact (eq_trans R (eq_trans (both _ _ H U l) (same _ _ _ _ _ X))).
Qed.
End NpcNextHistory.
