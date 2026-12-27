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
From Huma Require Import HumaDutIrqPack HumaDutEdge HumaDutModeTrace.
Module IrqSample.
Import IrqPack.
Lemma bound x m w : 0<w -> Z.land m (Z.ones w) = m -> 0<=Z.land x m<2^w.
Proof.
  intros W M. pose proof (Z.mod_pos_bound (Z.land x m) (2^w) (Z.pow_pos_nonneg 2 w ltac:(lia) ltac:(lia))) as B.
  rewrite <- Z.land_ones, <- Z.land_assoc,M in B by lia. exact B.
Qed.
Theorem captured start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  word st 232774 = Z.land (word old 235487) 0x222 /\
  word st 232767 = Z.land (word old 235487) 0x888 /\
  word st 232773 = word old 235486 /\ word st 232772 = word old 235491.
Proof.
  intros L old st. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  assert (S : row_at cells 846 808 = Some (RV.Eqn 232774 32 true None
    (RV.resize 32 (soft 32 235487 848 846)))) by (vm_compute;reflexivity).
  assert (M : row_at cells 846 801 = Some (RV.Eqn 232767 12 true None
    (RV.resize 12 hard))) by (vm_compute;reflexivity).
  pose proof (U _ _ _ S eq_refl eq_refl _
    (resize_same d old 32 _ _ ltac:(lia) (bound _ 0x222 32 ltac:(lia) eq_refl)
     (soft_value d old H 235487 848 846 32 ltac:(vm_compute;auto) (or_intror eq_refl)))) as A.
  pose proof (U _ _ _ M eq_refl eq_refl _
    (resize_same d old 12 _ _ ltac:(lia) (bound _ 0x888 12 ltac:(lia) eq_refl)
     (hard_value d old H))) as B.
  pose proof (EdgeRetire.capture _ _ _ 232773 32 235486 846 807 848 845 H U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)) as C.
  pose proof (EdgeRetire.capture _ _ _ 232772 32 235491 846 806 848 850 H U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)) as D.
  cbn [RV.lhs] in A,B. fold st old in A,B,C,D.
  split;[unfold word at 1;rewrite A;reflexivity|].
  split;[unfold word at 1;rewrite B;reflexivity|].
  unfold word. rewrite C,D. split;reflexivity.
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma union e a b :
  row_at cells 16 641 = Some (assignment 208552 32 (VExprBinOp VBinBOr a b)) ->
  ev d st a = value 32 (Z.land (Z.land e 0x222) 0x222) ->
  ev d st b = value 32 (Z.land (Z.land e 0x888) 0xa88) ->
  rd d st 208552 = value 32 (Z.land e 0xaaa).
Proof.
  intros T A B. apply (compute _ _ H _ _ _ _ _ _ T).
  apply resize_same;[lia|exact (bound e 0xaaa 32 ltac:(lia) eq_refl)|].
  unfold ev. cbn [evalExpr]. unfold ev in A,B. rewrite A,B.
  change (value 32 (Z.lor (((Z.land (Z.land e 0x222) 0x222) mod 2^32) mod 2^32)
    (((Z.land (Z.land e 0x888) 0xa88) mod 2^32) mod 2^32)) = value 32 (Z.land e 0xaaa)).
  rewrite !Zmod_mod, <- !Z.land_ones, <- !Z.land_assoc, <- Z.land_lor_distr_r by lia. reflexivity.
Qed.
End Circuit.
End IrqSample.
