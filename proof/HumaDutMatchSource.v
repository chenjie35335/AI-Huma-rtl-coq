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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqRead HumaDutMatchFtqView
  HumaDutMatchFtqOrigin HumaDutMatchFtqEdge HumaDutMatchFtqLogic
  HumaDutMatchDiagTrace HumaDutMatchDiagJoint HumaDutMatchDiagAll
  HumaDutMatchReplay HumaDutMatchFront HumaDutLoadCore HumaDutLoadDecode
  HumaDutStq HumaDutChecker HumaDutPriority.
Import MatchFront MatchFtqRead.
Module MatchSource.
(* The word, hit mask, fault and address have one shared provenance. *)
Fixpoint trace env snapshots j q :=
  match j with
  | O => Prior (MatchFtq.item (cycle snapshots O) q)
  | S h => if MatchFtqEdge.writes (cycle snapshots h) q
           then allocation env snapshots h else trace env snapshots h q
  end.
Definition provenance_at env snapshots j i :=
  trace env snapshots j (ftq (cycle snapshots j) i).
Definition group env snapshots j i := decode snapshots (provenance_at env snapshots j i).
Definition instruction g l := bitSlice g (130+32*l) (130+32*l+32).
Lemma recorded start env snapshots j q :
  DutTrace.legal start env snapshots j ->
  MatchDiagTrace.history snapshots j q = decode snapshots (trace env snapshots j q).
Proof.
  intro L. induction j as [|j IH];[reflexivity|].
  pose proof (DutEdge.previous _ _ _ _ L) as P.
  cbn [MatchDiagTrace.history trace]. unfold cycle.
  destruct (MatchFtqEdge.writes _ _);[exact (replay_hold _ _ _ _ P)|exact (IH P)].
Qed.
Lemma stored_word snapshots j q l : 0<=q<64 -> 0<=l<8 ->
  MatchFtqOrigin.history snapshots j q l =
    instruction (MatchDiagTrace.history snapshots j q) l.
Proof.
  intros Q L. induction j as [|j IH].
  - cbn [MatchFtqOrigin.history MatchDiagTrace.history]. unfold instruction.
    pose proof (proj1 (forallb_forall _ _) (MatchFtq.fields _ Q) (Z.to_nat l)
      (proj2 (in_seq 8 0 (Z.to_nat l)) ltac:(lia))) as F.
    cbv beta in F. rewrite Z2Nat.id in F by lia.
    symmetry. exact (MatchFtq.field_value _ _ _ _ _ 32 Q F ltac:(lia) ltac:(lia)).
  - cbn [MatchFtqOrigin.history MatchDiagTrace.history]. unfold MatchReplay.at_cycle.
    destruct (MatchFtqEdge.writes _ _);[reflexivity|exact IH].
Qed.
Lemma fetched start env snapshots j i :
  DutTrace.legal start env snapshots j -> (i<8)%nat ->
  MatchFtqOrigin.fetched snapshots j i =
    instruction (group env snapshots j i) (lane (cycle snapshots j) i).
Proof.
  intros L I. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
  destruct (read _ _ _ H U I) as [Q [N _]].
  unfold MatchFtqOrigin.fetched,group,provenance_at,cycle,MatchReplay.at_cycle. cbv zeta.
  rewrite (stored_word _ _ _ _ Q N),(recorded _ _ _ _ _ L). reflexivity.
Qed.
Lemma earlier env snapshots j q k :
  trace env snapshots j q=Sent k -> (k<j)%nat.
Proof.
  induction j;cbn [trace];[discriminate|].
  destruct (MatchFtqEdge.writes _ _);intro E;[pose proof (before _ _ _ _ E);lia|specialize (IHj E);lia].
Qed.
Definition matches env snapshots j i :=
  let st:=cycle snapshots (S j) in
  (LoadLogic.flag st 206619=true \/ LoadDecode.accepted st=true) ->
  MatchReplay.dispatched snapshots j i =
    instruction (group env snapshots j i) (lane (cycle snapshots j) i).
Definition diagnostics env snapshots j :=
  let st:=cycle snapshots j in
  forall i, (i<8)%nat -> MatchDiagJoint.active env j st i ->
    MatchDiagAll.consistent st i (group env snapshots j i).
Theorem reduce_match start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let prev:=cycle snapshots j in let st:=cycle snapshots (S j) in
  let i:=Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) prev i ->
  (PhysicalChecker.matching prev st i <-> matches env snapshots j i).
Proof.
  intros L prev st i E. unfold prev,st,i,cycle. rewrite (MatchFtqOrigin.reduction _ _ _ _ L E).
  unfold MatchFtqOrigin.source,matches. cbv zeta.
  rewrite (fetched _ _ _ _ _ (DutEdge.previous _ _ _ _ L) (proj1 (Slots.on_trace _ _ _ _ L))).
  reflexivity.
Qed.
Theorem reduce_diagnostics start env snapshots j :
  DutTrace.legal start env snapshots j ->
  (MatchDiagAll.ports (fst (snapshots j)) <-> diagnostics env snapshots j).
Proof.
  intro L. rewrite (MatchDiagAll.reduction_all _ _ _ _ L).
  unfold MatchDiagAll.invariant,diagnostics,MatchDiagJoint.selected,group,provenance_at,cycle.
  cbv zeta. split;intros A i I G;specialize (A _ I G).
  - rewrite (recorded _ _ _ _ _ L) in A. exact A.
  - rewrite (recorded _ _ _ _ _ L). exact A.
Qed.
End MatchSource.
