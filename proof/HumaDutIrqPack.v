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
From Huma Require Import HumaDutIrqBits HumaDutEdge HumaDutModeTrace.
Module IrqPack.
Import IrqBits.
Definition single k w p n i := tap_expr 1 (Tap k w (Some i) p n).
Definition group e := join 4 3 e (RV.lit 3 0).
Definition pair e := join 2 1 e (RV.lit 1 0).
Definition soft w k p n := let t := single k 32 p n in
  join w 6 (join (w-6) 4 (RV.lit (w-10) 0) (group (t 9)))
    (join 6 2 (group (t 5)) (pair (t 1))).
Definition hard := let t := single 235487 32 848 846 in
  join 12 8 (group (t 11)) (join 8 4 (group (t 7)) (group (t 3))).
Definition lines := let t := single 232767 12 846 801 in
  join 32 12 (RV.lit 20 0)
   (join 12 8 (join 4 2 (pair (t 11)) (pair (t 9))) (join 8 4 (group (t 7)) (group (t 3)))).
Section Circuit.
Variables d st:State.
Hypothesis H : observed d st.
Lemma one k w p n i : located p n k w -> 0<=i<w -> w<2^32 ->
  ev d st (single k w p n i) = value 1 (piece (word st k) i).
Proof.
  intros A B W. unfold piece. rewrite <- Reclaim.extract by lia.
  exact (RobFlags.bit_at _ _ H (Tap k w (Some i) p n) (ltac:(split;[exact A|cbn [offset size];lia]))).
Qed.
Ltac pack_bits :=
  repeat match goal with
  | |- ev _ _ _ = value _ (parts _ _ ?w ?n) =>
      refine (join_value d st w n _ _ _ _ ltac:(lia) ltac:(lia) _ _)
  | |- ev _ _ _ = value _ (piece _ _) =>
      apply one; [first [assumption|vm_compute;auto]|lia|lia]
  | |- ev _ _ _ = value _ 0 => reflexivity
  end.
Lemma soft_value k p n w : located p n k 32 -> w=12 \/ w=32 ->
  ev d st (soft w k p n) = value w (Z.land (word st k) 0x222).
Proof.
  intros A W. rewrite <- (smask _ _ W). unfold soft,sshape,group,pair,grp.
  destruct W as [-> | ->];pack_bits.
Qed.
Lemma hard_value : ev d st hard = value 12 (Z.land (word st 235487) 0x888).
Proof. rewrite <- mmask. unfold hard,mshape,group,grp. pack_bits. Qed.
Lemma lines_value : ev d st lines = value 32 (Z.land (word st 232767) 0xa88).
Proof. rewrite <- lmask. unfold lines,lshape,pair,group,grp. pack_bits. Qed.
End Circuit.
End IrqPack.
