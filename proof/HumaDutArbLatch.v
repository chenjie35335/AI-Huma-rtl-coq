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
From Huma Require Import HumaDutCapture.
Module ArbLatch.
Definition dest c := Tap 307250 126 (Some ((17-pos c)*7)) 504 192.
Definition result c := Tap 307238 576 (Some ((17-pos c)*32)) 623 91.
Definition valid c :=
  Capture.ff 7 (Tap (id (address c)) 7 None (page (address c)) (idx (address c))) (dest c) /\
  Capture.ff 32 (Tap (id (payload c)) 32 None (page (payload c)) (idx (payload c))) (result c).
Lemma checked : Forall valid ports.
Proof. do 18 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Definition issued st a c :=
  (bitSlice (word st 307272) (pos c) (pos c+1) =? 1) && (pick st 7 (dest c) =? a).
Definition term st a c := if issued st a c then pick st 32 (result c) else 0.
Definition pending st a :=
  if existsb (issued st a) ports then Some (fold_right Z.lor 0 (map (term st a) ports)) else None.
Lemma sample d st after (H:observed d st) (U:DutEdge.updates d st after) a c :
  valid c -> Arb.hit after a c = issued st a c /\ Arb.term after a c = term st a c.
Proof.
  intros [T V].
  pose proof (Capture.capture _ _ _ H U _ _ _ T) as P.
  pose proof (Capture.capture _ _ _ H U _ _ _ V) as Q.
  change (word after (id (address c)) = pick st 7 (dest c)) in P.
  change (word after (id (payload c)) = pick st 32 (result c)) in Q.
  pose proof (EdgeRetire.capture _ _ _ 256009 18 307272 862 1277 510 1183 H U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)) as W.
  assert (E:word after 256009 = word st 307272) by (unfold word;rewrite W;reflexivity).
  assert (F:Arb.hit after a c = issued st a c).
  { unfold Arb.hit,issued. cbn [pick wen offset key]. rewrite E,P. reflexivity. }
  split;[exact F|]. unfold Arb.term,term. rewrite F,Q. reflexivity.
Qed.
Theorem on_trace start env snapshots j a :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots j) in let after := fst (snapshots (S j)) in
  write after a = if flag after PhysicalGuard.running then pending st a else Some 0.
Proof.
  intros L st after. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  assert (M:map (Arb.term after a) ports = map (term st a) ports).
  { apply map_ext_in. intros c I. exact (proj2 (sample d st after H U a c
      (proj1 (Forall_forall _ _) checked _ I))). }
  assert (B:existsb (Arb.hit after a) ports = existsb (issued st a) ports).
  { clear M. pose proof checked as P. induction P as [|c cs T P IH];[reflexivity|].
    cbn [existsb]. rewrite (proj1 (sample d st after H U a c T)),IH;reflexivity. }
  unfold write,pending,merge. rewrite M,B. reflexivity.
Qed.
End ArbLatch.
