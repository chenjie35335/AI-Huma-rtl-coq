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
From Huma Require Import HumaDutCsrEvent HumaDutNpcRob HumaDutNpcTrace.
Module NpcEvent.
(* The event captured on the same edge as nextpc records ROB exception
   rather than the decoder classification of an interrupted instruction. *)
Lemma captured start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  word (fst (snapshots (S j))) 232765 = word (fst (snapshots j)) 89897.
Proof.
  intro L. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  unfold word. rewrite (EdgeRetire.capture _ _ _ 232765 1 89897 846 799 288 72 H U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)). reflexivity.
Qed.

Lemma irq_zero d st :
  observed d st -> DutTrace.signal st 208710 4 0 -> word st 208728 = 0.
Proof.
  intros H Z.
  pose proof (read_at _ _ H 208710 4 134 46 _ ltac:(vm_compute;auto) Z) as C.
  assert (A : rd d st 208717 = value 1 0).
  { apply (compute _ _ H 208717 1 156 943 (VExprUniOp VUniOr (node 208710)) _
      ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in C. now rewrite C. }
  destruct (get _ _ H 104581 1 105 113 ltac:(vm_compute;auto)) as [W V].
  assert (B : rd d st 208728 = value 1 0).
  { apply (compute _ _ H 208728 1 160 14 (VExprBinOp VBinBAnd (node 104581) (node 208717)) _
      ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in A,V. rewrite V,A.
    change (0 <= word st 104581 < 2) in W.
    assert (word st 104581 = 0 \/ word st 104581 = 1) as [-> | ->] by lia;reflexivity. }
  rewrite (proj2 (get _ _ H 208728 1 160 14 ltac:(vm_compute;auto))) in B. now injection B.
Qed.
Lemma trap_source d st :
  observed d st -> PhysicalEvent.sources st ->
  (word st 208728 <> 0 \/ word st 99521 <> 0) -> word st 232765 = 1.
Proof.
  intros H (c & sync & C & [_ S] & [_ X] & _) E.
  unfold word. rewrite X. unfold PhysicalEvent.raised.
  destruct (c =? 0) eqn:Z; [|reflexivity].
  apply Z.eqb_eq in Z. subst c.
  destruct sync; [reflexivity|]. exfalso.
  destruct E as [B|B].
  - exact (B (irq_zero d st H C)).
  - apply B. unfold word. now rewrite S.
Qed.

Theorem trap_dispatch start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  PhysicalEvent.sources st ->
  (word st 208728 <> 0 \/ word st 99521 <> 0) ->
  word prev 89879 = 1 /\ word prev 58583 = 1 /\ word prev 158389 = word prev 331438.
Proof.
  intros L st prev C T.
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (DutEdge.at_edge _ _ _ _ L) as [p [P _]].
  pose proof (trap_source d st H C T) as X. unfold st in X. rewrite (captured _ _ _ _ L) in X.
  pose proof (NpcRob.exception_flush _ _ P ltac:(rewrite X;discriminate)) as Z.
  exact (conj Z (conj (NpcRob.flush_mask _ _ P ltac:(rewrite Z;discriminate))
                   (NpcRob.redirect _ _ P ltac:(rewrite Z;discriminate)))).
Qed.

(* Faults and IRQs select the architectural flush target and require no
   premise on instruction completion or on the interrupted BRU result. *)
Definition paths prev st i :=
  let p := prior prev i pc pc_in in
  if negb (word st 208728 =? 0) then word prev 331438 = word st 224391
  else if negb (word st 99521 =? 0) then word prev 331438 = base (word st 99489)
  else if word st 209125 =? 0 then Npc.result prev i = p
  else if negb (word prev 89879 =? 0) then
    word prev 331438 = branch (word st 98991) (word st 74271) ((p+4) mod 2^32)
  else if ctl prev i then
    target prev i = branch (word st 98991) (word st 74271) ((p+4) mod 2^32)
  else word st 98991 = 0 /\ word prev (rvc i) = 0.

Theorem flow start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i < 8)%nat ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  PhysicalEvent.sources st -> paths prev st i -> Priority.flow prev st i.
Proof.
  intros L I st prev C P.
  apply (NpcTrace.flow _ _ _ _ st i (DutEdge.previous _ _ _ _ L) I).
  fold prev. unfold paths in P. unfold NpcTrace.correspondence. cbn zeta in P |- *.
  pose proof (trap_dispatch _ _ _ _ L C) as T. fold prev st in T.
  destruct (word st 208728 =? 0) eqn:IRQ; cbn [negb] in P |- *.
  2: { apply Z.eqb_neq in IRQ. destruct (T (or_introl IRQ)) as [F [_ R]].
       rewrite F,R. split;[discriminate|exact P]. }
  destruct (word st 99521 =? 0) eqn:Trap; cbn [negb] in P |- *.
  2: { apply Z.eqb_neq in Trap. destruct (T (or_intror Trap)) as [F [_ R]].
       rewrite F,R. split;[discriminate|exact P]. }
  destruct (word st 209125 =? 0);[exact P|].
  destruct (word prev 89879 =? 0) eqn:Flush;cbn [negb] in P |- *;[exact P|].
  apply Z.eqb_neq in Flush.
  destruct (DutEdge.at_edge _ _ _ _ L) as [d [H _]].
  now rewrite (NpcRob.redirect _ prev H Flush).
Qed.

Theorem trap_slot start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i < 8)%nat ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  PhysicalEvent.sources st -> (word st 208728 <> 0 \/ word st 99521 <> 0) ->
  EdgeRetire.rob_valid prev i = 1 -> i = 0%nat /\ prior prev i nextpc nextpc_in = word prev 331438.
Proof.
  intros L I st prev C T. destruct (trap_dispatch _ _ _ _ L C T) as [F [M R]].
  unfold EdgeRetire.rob_valid. fold prev in F,M,R. rewrite M.
  intro V. split.
  - do 8 (destruct i;[reflexivity || discriminate V|]). lia.
  - unfold prev. rewrite (NpcTrace.on_trace _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I).
    fold prev. unfold Npc.result,branch. rewrite F. exact R.
Qed.
End NpcEvent.
Print Assumptions NpcEvent.flow.
Print Assumptions NpcEvent.trap_slot.
