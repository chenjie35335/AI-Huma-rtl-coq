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
From Huma Require Import HumaDutWalkNext HumaDutWalkNextBits HumaDutWalkNextPa
  HumaDutWalkTrace HumaDutWalkPorts HumaDutRetirement.
Import WalkNext LoadLogic.
Module WalkStep.
(* The FTQ packet precedes retirement. Its page number is combined with
   the low twelve bits of the original fetch-group VA plus 4*slot. *)
Definition records old st i :=
  (flag st 100163 = true -> bitSlice (data old i) 129 130 = 1 /\ bitSlice (data old i) 97 129 = word st 100166) /\
  (flag st 100179 = true -> bitSlice (data old i) 64 65 = 1 /\ bitSlice (data old i) 32 64 = word st 100188) /\
  (flag st 100193 = true -> iv old i true = true /\ bitSlice (fetch old i) 96 128 = word st 100207) /\
  (flag st 100216 = true -> iv old i false = true /\ bitSlice (fetch old i) 64 96 = word st 100226) /\
  Z.b2z (negb (FetchValid.fault old i)) = word st 100065 /\
  (flag st 100065 = true -> WalkPa.physical old i = word st 100039).
Theorem refine start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  Priority.event (env j) (env (S j)) old i -> CsrIrq.taken old = false ->
  records old st i -> Retirement.translation old st i.
Proof.
  intros L I old st E T (D & B & F & W & V & P).
  destruct (packets _ _ _ _ i L I) as (D1 & D2 & A1 & A2 & A3 & A4).
  pose proof (WalkBits.previous_valid _ _ _ _ i true L I E) as U.
  pose proof (WalkBits.previous_valid _ _ _ _ i false L I E) as Y.
  pose proof (WalkPa.previous_pa _ _ _ _ i L I) as Q.
  fold old st in D1,D2,A1,A2,A3,A4,U,Y,Q.
  unfold Retirement.translation. unfold iv_col in U,Y.
  rewrite D1,D2,A1,A2,A3,A4,U,Y,T,Q.
  split;[exact D|]. split;[exact B|].
  split;[intro X;rewrite (proj1 (F X));exact (conj eq_refl (proj2 (F X)))|].
  split;[intro X;rewrite (proj1 (W X));exact (conj eq_refl (proj2 (W X)))|].
  exact (conj V P).
Qed.
Theorem on_event start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) old i -> CsrIrq.taken old = false ->
  records old st i -> forall n, (2<=n<=11)%nat -> WalkPorts.passes st n.
Proof.
  intros L old st i E T Z. apply (WalkTrace.check _ _ _ _ L).
  pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
  pose proof (FetchValid.previous _ _ _ _ i L I E) as F. fold old st in F.
  unfold WalkTrace.contract. fold old st i. rewrite F,T.
  exact (refine _ _ _ _ i L I E T Z).
Qed.
End WalkStep.
