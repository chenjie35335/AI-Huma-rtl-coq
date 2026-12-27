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
From Huma Require Import HumaDutTrapLogic HumaDutIrqTarget HumaDutTrapPriority HumaDutWbBase.
From Huma Require Import HumaDutIrqPack HumaDutIrqCapture HumaDutEdge HumaDutModeTrace HumaCsrChecker.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
Local Open Scope Z_scope.
Module IrqEnabled.
Import IrqPack.
Definition enabled st := Z.land (Z.land (word st 235487) (word st 235486)) 0xaaa.
Lemma bound x y : 0<=band x y<2^32.
Proof.
  pose proof (Z.mod_pos_bound (band x y) (2^32) ltac:(lia)) as R.
  unfold band in *. rewrite !Zmod_mod, <- !Z.land_ones by lia.
  rewrite !Zmod_mod, <- !Z.land_ones in R by lia.
  repeat rewrite <- Z.land_assoc in R. repeat rewrite <- Z.land_assoc. exact R.
Qed.
Lemma masked q e : band (Z.land q 0xaaa) e = Z.land (Z.land q e) 0xaaa.
Proof.
  unfold band. rewrite !Zmod_mod, <- !Z.land_ones by lia.
  rewrite <- !Z.land_assoc, (Z.land_comm (Z.ones 32) (Z.land e (Z.ones 32))).
  rewrite <- !Z.land_assoc, (Z.land_assoc 0xaaa e), (Z.land_comm 0xaaa e),
      <- !Z.land_assoc. reflexivity.
Qed.
Lemma both d st k p n a b x y :
  observed d st ->
  row_at cells p n = Some (assignment k 32 (VExprBinOp VBinBAnd a b)) ->
  ev d st a = value 32 x -> ev d st b = value 32 y ->
  good d st 32 (node k) (band x y).
Proof.
  intros H R A B. split;[apply bound|]. apply (compute _ _ H _ _ _ _ _ _ R).
  apply resize_same;[lia|apply bound|].
  unfold ev. cbn [evalExpr]. unfold ev in A,B. rewrite A,B. reflexivity.
Qed.
Theorem on_trace start env snapshots j d :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  observed d st -> good d st 32 (node 208557) (enabled old).
Proof.
  intros L old st H.
  destruct (IrqSample.captured _ _ _ _ L) as (P & Q & E & D). fold old st in P,Q,E,D.
  pose proof (soft_value d st H 232774 846 808 32 ltac:(vm_compute;auto) (or_intror eq_refl)) as X.
  pose proof (lines_value d st H) as Y. rewrite P in X. rewrite Q in Y.
  pose proof (IrqSample.union d st H (word old 235487) (soft 32 232774 846 808) lines ltac:(vm_compute;reflexivity) X Y) as M.
  pose proof (proj2 (PhysicalPc.get _ _ H 232773 32 846 807 ltac:(vm_compute;auto))) as N.
  fold st in N. rewrite E in N.
  unfold enabled. rewrite <- masked.
  exact (both d st 208557 67 393 (node 208552) (node 232773) _ _ H ltac:(vm_compute;reflexivity) M N).
Qed.
End IrqEnabled.
