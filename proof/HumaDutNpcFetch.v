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
Module NpcFetch.
Section Circuit.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Local Notation R := (rd d st).
Definition vm := flag st 208733.
Definition valid_page := flag st 209065.
Definition fetched := if vm then valid_page else true.
Lemma page_checked : PhysicalGuard.active st -> word st 208728 = 0 ->
  word st 99521 = 0 -> fetched = true.
Proof.
  intros [A _] NoIRQ NoTrap.
  pose proof (NpcFault.no_page_fault d st H NoTrap) as PF.
  pose proof (tap_bit _ _ H 208733 42 277 ltac:(vm_compute;auto)) as VM.
  pose proof (tap_bit _ _ H 209065 160 318 ltac:(vm_compute;auto)) as OK.
  pose proof (tap_bit _ _ H 208728 160 14 ltac:(vm_compute;auto)) as IRQ.
  unfold flag in IRQ. rewrite NoIRQ in IRQ. change (B 208728 false) in IRQ.
  assert (V : B 104581 true) by
    exact (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) A).
  pose proof (gate_neg _ _ H 224094 161 438 209065 _ ltac:(vm_compute;reflexivity) OK) as Bad.
  pose proof (gate_and _ _ H 224128 162 369 208733 224094 _ _ ltac:(vm_compute;reflexivity) VM Bad) as Err.
  pose proof (gate_and _ _ H 224140 167 92 104581 224128 _ _ ltac:(vm_compute;reflexivity) V Err) as Act.
  pose proof (gate_drop _ _ H 224154 190 106 208728 224140 _ _ ltac:(vm_compute;reflexivity) IRQ Act) as X.
  pose proof (proj2 (PhysicalGuard.field _ _ _ _ X)) as Y.
  unfold word in PF. rewrite Y in PF. unfold fetched,vm,valid_page.
  destruct (flag st 208733),(flag st 209065);try reflexivity;discriminate.
Qed.

Lemma normal_fetch :
  PhysicalGuard.active st -> word st 208728 = 0 -> word st 99521 = 0 -> word st 209125 = 1.
Proof.
  intros A I N. pose proof (page_checked A I N) as Valid.
  pose proof (tap_bit _ _ H 208733 42 277 ltac:(vm_compute;auto)) as VM.
  pose proof (tap_bit _ _ H 209065 160 318 ltac:(vm_compute;auto)) as OK.
  assert (First : B 209080 true).
  { apply (compute _ _ H 209080 1 161 437
      (VExprCond (node 208733) (node 209065) (RV.lit 1 1)) _ ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in VM,OK.
    rewrite VM,OK. unfold fetched,vm,valid_page in Valid.
    destruct (flag st 208733),(flag st 209065);try reflexivity;discriminate. }
  assert (High : B 209082 true).
  { apply (compute _ _ H 209082 1 0 483
      (VExprUniOp VUniNeg (RV.resize 1 (RV.lit 1 0))) _ ltac:(vm_compute;reflexivity)). reflexivity. }
  pose proof (gate_and _ _ H 209087 162 367 209080 209082 _ _ ltac:(vm_compute;reflexivity) First High) as Need.
  pose proof (gate_and _ _ H 209124 167 90 209080 209087 _ _ ltac:(vm_compute;reflexivity) First Need) as Both.
  assert (Z1 : B 224624 false).
  { apply (compute _ _ H 224624 1 162 368
      (VExprBinOp VBinBAnd (node 209080) (RV.lit 1 0)) _ ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in First. now rewrite First. }
  assert (Z2 : B 224625 false).
  { apply (compute _ _ H 224625 1 167 91
      (VExprBinOp VBinBAnd (node 209087) (RV.lit 1 0)) _ ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in Need. now rewrite Need. }
  pose proof (gate_or _ _ H 224626 190 105 224624 224625 _ _ ltac:(vm_compute;reflexivity) Z1 Z2) as No.
  pose proof (gate_drop _ _ H 209125 191 81 224626 209124 _ _ ltac:(vm_compute;reflexivity) No Both) as Fetch.
  unfold word. now rewrite (proj2 (PhysicalGuard.field _ _ _ _ Fetch)).
Qed.
End Circuit.

(* The no-fetch/no-trap hold case of the reference mux cannot occur
   at an enabled sample. Remove that case entirely from the contract. *)
Definition paths prev st i :=
  let p := prior prev i pc pc_in in
  if negb (word st 208728 =? 0) then word prev 331438 = word st 224391
  else if negb (word st 99521 =? 0) then word prev 331438 = base (word st 99489)
  else if negb (word prev 89879 =? 0) then
    word prev 331438 = branch (word st 98991) (word st 74271) ((p+4) mod 2^32)
  else if ctl prev i then
    target prev i = branch (word st 98991) (word st 74271) ((p+4) mod 2^32)
  else word st 98991 = 0 /\ word prev (rvc i) = 0.

Theorem refine start env snapshots j i :
  DutTrace.legal start env snapshots j ->
  let st := fst (snapshots j) in PhysicalGuard.active st ->
  forall prev, paths prev st i -> NpcEvent.paths prev st i.
Proof.
  intros L st A prev P. unfold paths in P. unfold NpcEvent.paths. cbn zeta in P |- *.
  destruct (word st 208728 =? 0) eqn:I; [|exact P].
  destruct (word st 99521 =? 0) eqn:N; [|exact P].
  apply Z.eqb_eq in I,N. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  rewrite (normal_fetch d st H A I N). exact P.
Qed.

Theorem flow start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) prev i ->
  PhysicalEvent.sources st -> paths prev st i -> Priority.flow prev st i.
Proof.
  intros L st prev i E C P.
  exact (NpcEvent.flow _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L)) C
    (refine _ _ _ _ i L (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) prev P)).
Qed.
End NpcFetch.
Print Assumptions NpcFetch.flow.
