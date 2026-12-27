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
From Huma Require Import HumaDutNpcCert.
Module NpcTrace.
Import NpcCert.
Theorem on_trace start env snapshots j i :
  DutTrace.legal start env snapshots j -> (i<8)%nat ->
  let prev := fst (snapshots j) in
  prior prev i nextpc nextpc_in = Npc.result prev i.
Proof.
  intros L I prev. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (table prev i I) as [P N]. rewrite N. exact (decoded d prev H i (certified i I) P).
Qed.

(* The reference event cone is already reduced in PhysicalPc.reference.
   Split its comparison with the actual ROB selector in decreasing priority:
   interrupts, exceptions, redirects, then fall-through. *)
Definition correspondence prev st i :=
  let p := prior prev i pc pc_in in
  if negb (word st 208728 =? 0) then
    word prev 89879 <> 0 /\ word prev 158389 = word st 224391
  else if negb (word st 99521 =? 0) then
    word prev 89879 <> 0 /\ word prev 158389 = base (word st 99489)
  else if word st 209125 =? 0 then
    Npc.result prev i = p
  else if negb (word prev 89879 =? 0) then
    word prev 158389 = branch (word st 98991) (word st 74271) ((p+4) mod 2^32)
  else if ctl prev i then
    target prev i = branch (word st 98991) (word st 74271) ((p+4) mod 2^32)
  else word st 98991 = 0 /\ word prev (rvc i) = 0.

Theorem flow start env snapshots j st i :
  DutTrace.legal start env snapshots j -> (i<8)%nat ->
  let prev := fst (snapshots j) in
  correspondence prev st i -> Priority.flow prev st i.
Proof.
  intros L I prev. unfold Priority.flow,prev. cbn zeta. rewrite (on_trace _ _ _ _ _ L I).
  fold prev. unfold correspondence,branch. cbn zeta.
  destruct (word st 208728 =? 0); cbn [negb].
  2: { intros [E V]. unfold Npc.result,branch. apply Z.eqb_neq in E. now rewrite E. }
  destruct (word st 99521 =? 0); cbn [negb].
  2: { intros [E V]. unfold Npc.result,branch. apply Z.eqb_neq in E. now rewrite E. }
  destruct (word st 209125 =? 0); [auto|].
  unfold Npc.result,branch. destruct (word prev 89879 =? 0); cbn [negb]; [|auto].
  destruct (ctl prev i); [auto|]. intros [G C]. unfold advance,step,branch. now rewrite G,C.
Qed.

Theorem property24 start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let prev := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let i := Slots.slot (env (S j)) in
  (Priority.event (env j) (env (S j)) prev i -> correspondence prev st i) ->
  Forall (DutTrace.guarded st) (nth 24 checker_ports []).
Proof.
  intros L prev st i C. apply (PhysicalPc.on_trace _ _ _ _ L).
  intro A. pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
  pose proof (flow _ _ _ _ st i (DutEdge.previous _ _ _ _ L) I
                (C (proj1 (EdgeRetire.active_iff _ _ _ _ L) A))) as F.
  unfold Priority.flow in F. unfold PhysicalPc.result.
  rewrite (previous _ _ _ _ _ _ _ L nextpc_ff),(previous _ _ _ _ _ _ _ L pc_ff).
  exact F.
Qed.
End NpcTrace.
Print Assumptions NpcTrace.on_trace.
Print Assumptions NpcTrace.property24.
