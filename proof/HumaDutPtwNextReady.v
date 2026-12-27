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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutPtwNextEdge.
Import PtwEdge.
From Huma Require Import HumaDutPtwNextLevel HumaDutPtwNextReg.
From Huma Require Import HumaDutPtwNextVpn.
From Huma Require Import HumaDutPtwNextAddress.
Import PtwAddress.
From Huma Require Import HumaDutPtwNextHit.
Import PtwHit.
From Huma Require Import HumaDutPtwNextState.
Import PtwState.
From Huma Require Import HumaDutPtwNextFsm HumaDutPtwNextRoute.
Import PtwFsm PtwRoute PtwVpn.
From Huma Require Import HumaDutPtwNextPacket.
Import PtwPacket.
From Huma Require Import HumaDutPtwNextClient.
Import PtwClient.
From Huma Require Import HumaDutPtwNextSave HumaDutReadTree.
Import PtwSave.
From Huma Require Import HumaDutPtwNextPublish HumaDutPtwNextHistory HumaDutPtwNextPair.
Import PtwPublish PtwHistory PtwPair.
From Huma Require Import HumaDutPtwNextResponse.
Import PtwResponse.
From Huma Require Import HumaDutPtwNextValid HumaDutPtwNextKeep HumaDutPtwNextAligned.
From Huma Require Import HumaDutPtwNextDirect.
Module PtwReady.
Section Logic.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Local Notation B := (PhysicalGuard.read d st).
Local Notation F := (flag st).
Lemma raw_reply : F 330094=true -> F 271565=true.
Proof.
  intro R.
  destruct (PtwDirect.miss _ _ H 330094 156 333 160023 330086 124 355 133 603
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) R) as [X K].
  pose proof (PtwDirect.skip _ _ H U 330086 133 603 160023 381737 330085 1141 124 355 131 190
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) X K) as T.
  set (t:=Tap 330097 60 (Some 58) 119 290).
  pose proof (RobFlags.bit_at _ _ H t ltac:(unfold t;vm_compute;repeat constructor;discriminate)) as A.
  pose proof (tap_bit _ _ H 330058 129 885 ltac:(vm_compute;auto)) as B0.
  assert (V:B 330085 (if pick st 1 t =? 1 then F 330058 else false)).
  { apply (compute _ _ H 330085 1 131 190 (VExprCond (tap_expr 1 t) (node 330058) (RV.lit 1 0)) _ ltac:(unfold t;vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in A. unfold PhysicalGuard.read in B0.
    rewrite A,B0. destruct (pick st 1 t =? 1),(F 330058);reflexivity. }
  rewrite (ReadRoute.bit_value _ _ _ _ V) in T.
  destruct (pick st 1 t =? 1);[|discriminate].
  pose proof (PtwDirect.skip _ _ H U 330058 129 885 160023 381720 330057 1124 124 355 124 357
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) X T) as Y.
  pose proof (ReadTree.select_bit _ _ H 330056 122 279 159374 (RV.lit 1 1) (RV.lit 1 0)
    _ true false ltac:(vm_compute;reflexivity) (tap_bit _ _ H 159374 119 291 ltac:(vm_compute;auto))
    ltac:(split;[cbn;lia|reflexivity]) ltac:(split;[cbn;lia|reflexivity])) as M.
  pose proof (ReadRoute.bit_value _ _ _ _
    (mux_value _ _ H 330057 1 124 357 (tap_expr 1 t) 330056 381719
      (Z.b2z (if F 159374 then true else false)) ltac:(unfold t;vm_compute;reflexivity)
      ltac:(lia) ltac:(destruct (F 159374);cbn;lia) A M
      (U 381719 8%nat 1123%nat ltac:(vm_compute;reflexivity)))) as N.
  rewrite N in Y. destruct (F 159374) eqn:E;[|discriminate].
  exact (proj1 (PtwDirect.hit _ _ H 159374 119 291 271565 159373 874 313 115 266
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) E)).
Qed.
End Logic.
End PtwReady.
