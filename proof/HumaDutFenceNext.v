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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPc.
From Huma Require Import HumaDutTrapLogic.
From Huma Require Import HumaDutTrapLogic HumaDutTrapPriority HumaDutCapture
  HumaDutFenceBank HumaDutFence HumaDutEdge HumaDutPriority.
Module FenceNext.
Import RobFlags TrapPriority.
Definition iflush := List.repeat (TrapLogic.event 10) 8.
Definition sflush := List.repeat (TrapLogic.event 9) 8.
Lemma iflush_checked : Capture.checked fencei iflush.
Proof. certify_ff. Qed.
Lemma sflush_checked : Capture.checked sfence sflush.
Proof. certify_ff. Qed.
Lemma sampled st i : (i < 8)%nat ->
  Capture.prior st i fencei iflush = bitSlice (word st 89888) 10 11 /\
  Capture.prior st i sfence sflush = bitSlice (word st 89888) 9 10.
Proof. do 8 (destruct i; [intro;split;reflexivity|]). lia. Qed.

Theorem capture start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  source st i fencei = bitSlice (word old 89888) 10 11 /\
  source st i sfence = bitSlice (word old 89888) 9 10.
Proof.
  intros L N old st. unfold st.
  rewrite (Capture.previous _ _ _ _ _ _ i L iflush_checked),
    (Capture.previous _ _ _ _ _ _ i L sflush_checked).
  exact (sampled old i N).
Qed.
Definition regular st :=
  pages st = 0 /\ on st 0 12 = false /\ CsrIrq.taken st = false /\ flag st 89879 = true.
Theorem classify d st : observed d st -> regular st ->
  (kind st 0 = 13 -> word st 89888 = 1024) /\
  (kind st 0 = 12 -> word st 89888 = 512).
Proof.
  intros H [P [B [I F]]]. rewrite (encoded d st H),P,B,I,F.
  split;intros K;rewrite K;reflexivity.
Qed.
Theorem broadcast start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  (kind old 0 = 13 -> regular old -> source st i fencei = 1) /\
  (kind old 0 = 12 -> regular old -> source st i sfence = 1).
Proof.
  intros L N old st. destruct (capture _ _ _ _ i L N) as [A B]. fold old st in A,B.
  destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
  split; intros K R; destruct (classify d old H R) as [U V].
  - rewrite A,(U K). reflexivity.
  - rewrite B,(V K). reflexivity.
Qed.
End FenceNext.
