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
From Huma Require Import HumaDutIrqPack HumaDutIrqCapture HumaDutIrqEnabled HumaDutIrqAllow HumaCsrChecker.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
Local Open Scope Z_scope.
Module IrqCandidates.
Import IrqEnabled IrqAllow IrqPack.
Definition deleg st := word st 235491.
Definition mask st := Z.land (deleg st) 0x222.
Definition machine st := gate32 (gm st) (band (enabled st) (inv32 (mask st))).
Definition supervisor st := gate32 (gs st) (band (enabled st) (mask st)).
Definition candidates st := if machine st mod 2^32 =? 0 then supervisor st else machine st.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma inv e x : ev d st e = value 32 (Z.land x 0x222) ->
  ev d st (VExprUniOp VUniNeg (RV.resize 32 e)) = value 32 (inv32 (Z.land x 0x222)).
Proof.
  intro X. pose proof (resize_same d st 32 e _ ltac:(lia) (IrqSample.bound x 0x222 32 ltac:(lia) eq_refl) X) as U.
  unfold ev. cbn [evalExpr]. unfold ev in U. rewrite U.
  reflexivity.
Qed.
Lemma invert x :
  ev d st (soft 32 232772 846 806) = value 32 (Z.land x 0x222) ->
  rd d st 79945 = value 32 (inv32 (Z.land x 0x222)).
Proof.
  intro X. apply (compute _ _ H 79945 32 11 63
    (VExprUniOp VUniNeg (RV.resize 32 (soft 32 232772 846 806))) _ ltac:(vm_compute;reflexivity)).
  apply resize_same;[lia| |exact (inv _ _ X)].
  unfold inv32. pose proof (IrqSample.bound x 0x222 32 ltac:(lia) eq_refl). lia.
Qed.
Lemma present x :
  good d st 32 (node 208594) x ->
  PhysicalGuard.read d st 208661 (negb (x mod 2^32 =? 0)).
Proof.
  intros [N X]. apply (compute _ _ H 208661 1 113 78
    (VExprUniOp VUniOr (node 208594)) _ ltac:(vm_compute;reflexivity)).
  unfold ev,node,RV.resize,RV.cast in *. cbn [evalExpr] in X |- *. rewrite X.
  change (value 1 (Z.land ((Z.b2z (negb (x mod 2^32 =? 0)) mod 2) mod 2) 1) = value 1 (Z.b2z (negb (x mod 2^32 =? 0)))).
  destruct (x mod 2^32 =? 0);reflexivity.
Qed.
End Circuit.
Lemma choose d st a b :
  observed d st ->
  good d st 32 (node 208594) a -> good d st 32 (node 208645) b ->
  word st 208663 = (if a mod 2^32 =? 0 then b else a).
Proof.
  intros H M S.
  pose proof (proj2 (LoadLogic.mux d st H 208663 117 534 32 208661 (node 208594) (node 208645)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) (present _ _ H _ M) M S)) as X.
  unfold word. rewrite (WbBase.observed_pin _ _ _ _ _ X). destruct (a mod 2^32 =? 0);reflexivity.
Qed.
Theorem on_trace start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  word st 208663 = candidates old.
Proof.
  intros L old st. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (IrqAllow.captured _ _ _ _ d L H) as [M S]. fold old st in M,S.
  pose proof (IrqEnabled.on_trace _ _ _ _ d L H) as E. fold old st in E.
  pose proof (proj2 (proj2 (proj2 (IrqSample.captured _ _ _ _ L)))) as D. fold old st in D.
  pose proof (soft_value d st H 232772 846 806 32 ltac:(vm_compute;auto) (or_intror eq_refl)) as Y.
  rewrite D in Y.
  pose proof (invert d st H _ Y) as X.
  pose proof (both d st 208578 102 717 (node 208557) (node 79945) _ _
    H ltac:(vm_compute;reflexivity) (proj2 E) X) as B.
  pose proof (both d st 208639 102 718 (node 208557) (soft 32 232772 846 806) _ _
    H ltac:(vm_compute;reflexivity) (proj2 E) Y) as C.
  assert (Z0 : good d st 32 (RV.lit 32 0) 0) by (split;[lia|reflexivity]).
  apply (choose d st (machine old) (supervisor old) H).
  - exact (LoadLogic.mux d st H 208594 107 122 32 208527 (node 208578) (RV.lit 32 0)
      _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) M B Z0).
  - exact (LoadLogic.mux d st H 208645 107 123 32 208637 (node 208639) (RV.lit 32 0)
      _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) S C Z0).
Qed.
End IrqCandidates.
