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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutLoadFetch HumaDutEdgeRetire.
From Huma Require Import HumaDutLoadCore HumaDutFetchLine HumaDutRobFlags HumaDutMemoryValid
  HumaDutCsrIrq HumaDutWalkBank2 HumaDutPriority HumaDutPc.
From Huma Require Import HumaDutFetchValid HumaDutWalkBank0 HumaDutWalkBank1.
Module WalkNext.
(* The matched 130-bit ROB translation packet. No current TLB lookup
   occurs at retirement. FTQ and ROB history may outlive their TLB slots. *)
Definition packet i := nth i [199159;199321;199482;199644;199805;199966;200130;200291] 0.
Definition dt i pos := Tap (packet i) 130 (Some pos) 251 (114+29*i).
Definition it i pos := Tap (key (FetchLine.ftq i)) 447 (Some pos) 250 (249+17*i).
Definition data st i := word st (packet i).
Definition fetch st i := word st (key (FetchLine.ftq i)).
Definition dfields old st i :=
  source st i p0v = bitSlice (data old i) 129 130 /\
  source st i p1v = bitSlice (data old i) 64 65 /\
  source st i p0a = bitSlice (data old i) 97 129 /\
  source st i p1a = bitSlice (data old i) 32 64 /\
  source st i p2a = bitSlice (fetch old i) 96 128 /\
  source st i p3a = bitSlice (fetch old i) 64 96.
Definition field {A : Type} (t : nat -> A -> tap) (pos : A) := map (fun i => t i pos) (seq 0 8).
Lemma data_ff :
  checked p0v (field dt 129) /\ checked p1v (field dt 64) /\
  checked p0a (field dt 97) /\ checked p1a (field dt 32) /\
  checked p2a (field it 96) /\ checked p3a (field it 64).
Proof. certify_ff. Qed.
Theorem packets start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
  dfields (fst (snapshots j)) (fst (snapshots (S j))) i.
Proof.
  intros L I. destruct data_ff as (A & B & C & D & E & F). unfold dfields.
  rewrite (previous _ _ _ _ _ _ _ L A), (previous _ _ _ _ _ _ _ L B),
    (previous _ _ _ _ _ _ _ L C), (previous _ _ _ _ _ _ _ L D),
    (previous _ _ _ _ _ _ _ L E), (previous _ _ _ _ _ _ _ L F).
  do 8 (destruct i;[repeat split;reflexivity|]);lia.
Qed.
Definition iv_id i (top : bool) :=
  if top then nth i [177218;177234;177250;177269;177287;177306;177323;177340] 0
  else nth i [177215;177232;177248;177266;177284;177304;177321;177337] 0.
Definition iv_bit (top : bool) := if top then 129 else 128.
Definition iv st i top := pick st 1 (it i (iv_bit top)) =? 1.
Definition iv_col (top : bool) := if top then p2v else p3v.
Definition iv_at i (top : bool) := (483+3*i+if top then 1 else 0)%nat.
Definition iv_tap i top := Tap (iv_id i top) 1 None 306 (iv_at i top).
Definition iv_cert i top :=
  proper 1 (it i (iv_bit top)) /\
  row_at cells 306 (iv_at i top) = Some (assignment (iv_id i top) 1
    (VExprBinOp VBinLAnd (node (FetchValid.guard i)) (tap_expr 1 (it i (iv_bit top))))).
Lemma iv_table i top : (i<8)%nat -> iv_cert i top.
Proof. destruct top; do 8 (destruct i;[intro;vm_compute;repeat constructor;discriminate|]);lia. Qed.
Lemma iv_ff top : checked (iv_col top) (field iv_tap top).
Proof. destruct top;certify_ff. Qed.
Lemma iv_read st i top : (i<8)%nat ->
  prior st i (iv_col top) (field iv_tap top) = word st (iv_id i top).
Proof. destruct top; do 8 (destruct i;[intro;reflexivity|]);lia. Qed.
End WalkNext.
