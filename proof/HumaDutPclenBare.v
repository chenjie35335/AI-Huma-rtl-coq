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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutPriority HumaDutEdge
 HumaDutCsrIrq HumaDutIrqPolicy HumaDutRedirect HumaDutNpcNextControl
 HumaDutSeqTotal HumaDutNpc HumaDutNpcNextOrigin HumaDutPclenHold HumaDutPclenNext HumaDutPclenFifoOrigin.
Import Bus.
From Huma Require Import HumaDutNpcNextProducer HumaDutPclenFifoNext.
From Huma Require Import HumaDutPclenShared HumaDutPclenSharedNext
 HumaDutWalkNextIqOrigin HumaDutMatchFront HumaDutMatchSource.
Import PclenSharedNext.
Module PclenBare.
(* The Bare proof already identifies a post-reset IQ producer. Only the
   FTQ and F2B stages of that evidence are needed for instruction length. *)
Theorem sent env snapshots j :
  WalkIqOrigin.origin env snapshots j ->
  exists k, MatchSource.provenance_at env snapshots j (Slots.slot (env (S j))) = MatchFront.Sent k.
Proof.
  intros (h & k & t & W & F & _). exists k.
  exact (PclenShared.from_front env snapshots j (Slots.slot (env (S j))) h k W F).
Qed.
Theorem fixed seed env snapshots j :
  DutTrace.legal seed env snapshots (S j) ->
  WalkIqOrigin.origin env snapshots j ->
  word (fst (snapshots j)) (Npc.rvc (Slots.slot (env (S j)))) = 0.
Proof.
  intros L O. destruct (sent _ _ _ O) as [k S0].
  exact (PclenShared.fixed _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L)
    (proj1 (Slots.on_trace _ _ _ _ L)) S0).
Qed.
Lemma recover env snapshots j old st :
  let i := Slots.slot (env (S j)) in
  (CsrIrq.taken old = false -> WalkIqOrigin.origin env snapshots j) ->
  clean snapshots j old st i -> paths env snapshots j old st i.
Proof.
  intros i O A. destruct (CsrIrq.taken old) eqn:T.
  - unfold paths,route,clean in *. rewrite T in A |- *. exact A.
  - destruct (sent _ _ _ (O eq_refl)) as [k P].
    exact (shared env snapshots j old st i k P A).
Qed.
Theorem reduce seed env snapshots j :
  DutTrace.legal seed env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let old := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) old i ->
  IrqPolicy.arbitration old st ->
  (CsrIrq.taken old = false -> WalkIqOrigin.origin env snapshots j) ->
  clean snapshots j old st i -> IrqPolicy.paths old st i.
Proof.
  intros L st old i E C O P.
  exact (PclenSharedNext.reduce _ _ _ _ L E C (recover _ _ _ _ _ O P)).
Qed.
End PclenBare.
