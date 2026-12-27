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
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneSpan HumaDutRobDoneCapacity HumaDutRobDoneOccupancy HumaDutRobDoneCursor
 HumaDutRobDoneDispatch HumaDutRobDoneGrant HumaDutRobDoneProgress HumaDutWbBase.
Module RobRecover.
Definition redirect st := word st 236996.
Definition offset st := (redirect st - RobCursor.head st) mod 128.
Definition live st n := exists x, 0<=x<Done.count st /\ RobProgress.address st x = Z.of_nat n.
Definition resident st n := (n<128)%nat /\ live st n.
Definition in_window st := offset st < Done.count st.
Definition repair st := flag st 57664 = true /\ flag st 89879=false.
Section Circuit.
Variables d st:State.
Hypothesis H : observed d st.
Lemma offset_value : good d st 7 (node 58832) (offset st).
Proof.
  destruct (good_tap d st H 7 (Tap 236996 7 None 849 1024) ltac:(lia)
    ltac:(vm_compute;auto)) as [X A].
  destruct (good_tap d st H 7 (Tap 260315 7 None 865 1256) ltac:(lia)
    ltac:(vm_compute;auto)) as [Y V].
  split; [apply Z.mod_pos_bound;lia|].
  apply (compute _ _ H 58832 7 10 1214 (VExprBinOp VBinSub (node 236996) (node 260315))
    _ ltac:(vm_compute;reflexivity)).
  change (0<=redirect st<2^7) in X. change (0<=RobCursor.head st<2^7) in Y.
  change (ev d st (node 236996) = value 7 (redirect st)) in A.
  change (ev d st (node 260315) = value 7 (RobCursor.head st)) in V.
  unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in A,V. rewrite A,V.
  change (value 7 (Z.land (((redirect st mod 2^7 - RobCursor.head st mod 2^7) mod 2^7) mod 2^7)
    (Z.ones 7)) = value 7 ((redirect st - RobCursor.head st) mod 2^7)).
  rewrite Z.land_ones, !Z.mod_mod, (Z.mod_small _ _ X),(Z.mod_small _ _ Y) by lia. reflexivity.
Qed.
Lemma kept : word st 58833=offset st+1.
Proof.
  pose proof (RobDispatch.plus d st H (RobDispatch.cat7 (node 58832)) (RV.lit 8 1) _ 1 58833 42 138 ltac:(vm_compute;reflexivity)
    (RobDispatch.widen d st _ _ offset_value) ltac:(split;[lia|reflexivity])) as V.
  unfold word. rewrite (WbBase.observed_pin d st _ _ _ (proj2 V)).
  change ((offset st+1) mod 256 = offset st+1). apply Z.mod_small.
  pose proof (proj1 offset_value). lia.
Qed.
Lemma suspended : flag st 57664=true -> RobOccupancy.used st=0.
Proof.
  intro F.
  assert (T:flag st 58457=false).
  { destruct (flag st 58457) eqn:A; [|reflexivity].
    rewrite (RobOccupancy.ordinary _ _ H (proj1 (RobGrant.window _ _ H A))) in F. discriminate. }
  unfold RobOccupancy.used,RobSpan.count. rewrite (IrqWindow.blocked _ _ H T). reflexivity.
Qed.
End Circuit.
End RobRecover.
