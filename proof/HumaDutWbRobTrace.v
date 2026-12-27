From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutWbRob.
Module WbRobTrace.
Import WbRob.
(* A port contributing to the actual PRF write at S j carries the
   functional-unit completion from j. Other writers may target the same
   tag, so this theorem preserves the individual port value. *)
Theorem on_trace start env snapshots j w l r a :
  DutTrace.legal start env snapshots (S j) ->
  In (w,(l,r)) mapping ->
  let st := fst (snapshots j) in let after := fst (snapshots (S j)) in
  Arb.hit after a (fst l) = true ->
  enabled st w = true /\ regtag st w = a /\
  word after (id (Arb.payload (fst l))) = ArbInteger.result st r /\
  0 <= rob_idx st w < 128.
Proof.
  intros L M st after Hit.
  pose proof (wiring _ _ _ M) as W. pose proof W as T.
  destruct T as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FF & Fields).
  destruct (DutEdge.at_edge _ _ _ _ L) as [e [G U]].
  destruct (ArbLatch.sample e st after G U a (fst l) FF) as [Sel Val].
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [A B]]].
  destruct (B _ _ _ Retire.reset_row) as [z [Z V]]. destruct (bool1 z Z) as [b ->].
  assert (I : rd d st 2 = value 1 (Z.b2z b)) by exact (eq_trans (A _ _ _ Retire.reset_row) V).
  assert (R : flag st PhysicalGuard.running = b).
  { destruct (Retire.reset_path _ _ b H I) as [_ X].
    fold st in X. unfold flag,word. rewrite X. destruct b;reflexivity. }
  rewrite <- R in I.
  destruct (ArbVectors.route d st H I a (fst l) Fields) as [K Q].
  pose proof (eq_trans (eq_sym K) (eq_trans (eq_sym Sel) Hit)) as E.
  destruct (issued _ _ H _ _ _ _ W E) as (C & P & D & N).
  refine (conj C (conj P (conj _ N))).
  rewrite Q in Val. unfold Arb.term, ArbVectors.term in Val. rewrite Hit,E in Val.
  exact (eq_trans Val D).
Qed.
End WbRobTrace.
