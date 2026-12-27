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
From Huma Require Import HumaDutRobDoneIndex HumaDutSqNextEntries HumaDutSqNextFields.
Module RobUnpack.
Lemma pending_leaf d st n : observed d st -> (n<128)%nat ->
  bitSlice (SqNextEntries.entry st (n mod 8) (n/8)) 16 19 = RobIndex.phy_pending st n.
Proof.
  intros H N. assert (B:(n mod 8 < 8)%nat) by (apply Nat.mod_upper_bound;lia).
  assert (L:(n/8 < 16)%nat) by (apply Nat.div_lt_upper_bound;lia).
  pose proof (SqNextFields.read d st H (n mod 8) (n/8) 16 (SqNextEntries.start (n mod 8) (n/8) + 19) 3 B L eq_refl) as Q.
  unfold RobIndex.phy_pending,RobIndex.phy_idx.
  replace (256620 + 464 * Z.of_nat (n mod 8) + 29 * RobIndex.rank (n/8))
    with (SqNextEntries.start (n mod 8) (n/8)+19).
  - exact Q.
  - unfold SqNextEntries.start. change (256601 + 464 * Z.of_nat (n mod 8) +
      29 * RobIndex.rank (n/8) + 19 = 256620 + 464 * Z.of_nat (n mod 8) + 29 * RobIndex.rank (n/8)). lia.
Qed.
End RobUnpack.
