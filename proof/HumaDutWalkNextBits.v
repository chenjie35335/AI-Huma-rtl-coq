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
From Huma Require Import HumaDutWalkNext.
Import WalkNext.
Module WalkBits.
Lemma decoded d st i top :
  observed d st -> (i<8)%nat -> rd d st 2 = value 1 1 ->
  EdgeRetire.rob_valid st i = 1 ->
  word st (iv_id i top) = Z.b2z (negb (CsrIrq.taken st) && iv st i top).
Proof.
  intros H I R V. destruct (iv_table i top I) as [P X].
  destruct (FetchValid.table i I) as (T & _ & _ & Y & _).
  pose proof (proj1 (CsrIrq.actual _ _ H)) as A.
  assert (N : rd d st 177338 = value 1 (Z.b2z (negb (CsrIrq.taken st)))).
  { apply (compute _ _ H 177338 1 121 364 (VExprUniOp VUniNot (node 58447)) _ ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in A. rewrite A.
    destruct (CsrIrq.taken st);reflexivity. }
  pose proof (Dest.combine _ _ H _ _ _ _ _ true _ Y (FetchValid.live _ _ H _ T R V) N) as B.
  pose proof (RobFlags.bit_at _ _ H _ P) as F.
  assert (G : rd d st (iv_id i top) = value 1 (Z.b2z (negb (CsrIrq.taken st) && iv st i top))).
  { apply (compute _ _ H _ _ _ _ _ _ X).
    unfold ev,RV.resize,RV.cast,node. cbn [evalExpr]. unfold rd in B. unfold ev in F.
    rewrite B,F. unfold iv. destruct (CsrIrq.taken st), (_ =? _); reflexivity. }
  assert (L : located 306 (iv_at i top) (iv_id i top) 1) by (unfold located;rewrite X;split;reflexivity).
  rewrite (proj1 (typed _ _ H _ _ _ _ L)) in G. unfold word. now rewrite G.
Qed.
Theorem previous_valid start env snapshots j i top :
  DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  Priority.event (env j) (env (S j)) old i ->
  source st i (iv_col top) = Z.b2z (negb (CsrIrq.taken old) && iv old i top).
Proof.
  intros L I old st [_ [R V]]. pose proof (DutEdge.previous _ _ _ _ L) as Prev.
  destruct (DutInput.at_edge _ _ _ _ Prev) as [d [H [A D]]].
  unfold st. rewrite (Capture.previous _ _ _ _ _ _ _ L (iv_ff top)), iv_read by exact I.
  exact (decoded _ _ i top H I (eq_trans (A _ _ _ Retire.reset_row) (proj2 R)) V).
Qed.
End WalkBits.
