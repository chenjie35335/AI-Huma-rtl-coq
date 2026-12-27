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
From Huma Require Import HumaDutIrqPack HumaDutIrqCapture HumaDutIrqEnabled HumaDutCsrReadonly
  HumaDutEdge HumaDutInput HumaDutRetire HumaCsrChecker.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
Local Open Scope Z_scope.
Module IrqDeleg.
Definition valid st := Z.land (word st 235491) 0x222 = word st 235491.
Definition mask := let t := node 57283 in join 32 6 (join 26 4 (RV.lit 22 0) (IrqPack.group t))
  (join 6 2 (IrqPack.group t) (IrqPack.pair t)).
Lemma clear x : Z.land x 0x222 = x -> band x (inv32 0x222) = 0.
Proof.
  intro A. unfold band. rewrite !Zmod_mod, <- !Z.land_ones by lia.
  rewrite (Z.land_comm x), <- Z.land_assoc.
  rewrite <- A at 1. rewrite <- !Z.land_assoc.
  change (Z.land (Z.ones 32) (Z.land x 0) = 0). rewrite !Z.land_0_r. reflexivity.
Qed.
Lemma put x : band x 0x222 = Z.land x 0x222.
Proof.
  unfold band. rewrite !Zmod_mod, <- !Z.land_ones, <- !Z.land_assoc by lia. reflexivity.
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma write_value : valid st -> flag st 57283 = true ->
  word st 57389 = Z.land (word st 57385) 0x222.
Proof.
  intros V A. unfold valid in V.
  pose proof (tap_bit d st H 57283 306 240 ltac:(vm_compute;auto)) as G. rewrite A in G.
  assert (X : ev d st mask = value 32 0x222).
  { unfold mask,IrqPack.group,IrqPack.pair,join,node,ev,RV.cast. cbn [evalExpr].
    unfold PhysicalGuard.read in G. rewrite G. reflexivity. }
  assert (N : rd d st 57386 = value 32 (inv32 0x222)).
  { apply (compute _ _ H 57386 32 309 36 (VExprUniOp VUniNeg (RV.resize 32 mask)) _
      ltac:(vm_compute;reflexivity)).
    apply resize_same;[lia|unfold inv32;lia|].
    pose proof (resize_same d st 32 mask 0x222 ltac:(lia) ltac:(lia) X) as Y.
    unfold ev. cbn [evalExpr]. unfold ev in Y. rewrite Y. reflexivity. }
  pose proof (proj2 (IrqEnabled.both d st 57387 315 324 (node 235491) (node 57386) _ _
    H ltac:(vm_compute;reflexivity)
    (proj2 (PhysicalPc.get _ _ H 235491 32 848 850 ltac:(vm_compute;auto))) N)) as B.
  pose proof (proj2 (IrqEnabled.both d st 57388 315 323 (node 57385) mask _ _
    H ltac:(vm_compute;reflexivity)
    (proj2 (PhysicalPc.get _ _ H 57385 32 309 35 ltac:(vm_compute;auto))) X)) as C.
  rewrite (clear _ V) in B. rewrite put in C.
  assert (R : rd d st 57389 = value 32 (Z.land (word st 57385) 0x222)).
  { apply (compute _ _ H 57389 32 322 715 (VExprBinOp VBinBOr (node 57387) (node 57388)) _
      ltac:(vm_compute;reflexivity)).
    apply resize_same;[lia|apply IrqSample.bound;[lia|reflexivity]|].
    unfold ev. cbn [evalExpr]. fold (ev d st). rewrite B,C.
    change (value 32 (Z.lor 0 ((Z.land (word st 57385) 0x222 mod 2^32) mod 2^32)) =
            value 32 (Z.land (word st 57385) 0x222)).
    rewrite Z.lor_0_l,Zmod_mod,<- Z.land_ones,<- Z.land_assoc by lia. reflexivity. }
  unfold word at 1. rewrite (WbBase.observed_pin _ _ _ _ _ R). reflexivity.
Qed.
Lemma update : word st 323620 = (if flag st 57283 then word st 57389 else word st 235491).
Proof.
  pose proof (tap_bit d st H 57283 306 240 ltac:(vm_compute;auto)) as B.
  pose proof (PhysicalPc.get d st H 235491 32 848 850 ltac:(vm_compute;auto)) as Q.
  pose proof (PhysicalPc.get d st H 57389 32 322 715 ltac:(vm_compute;auto)) as F.
  pose proof (CsrReadonly.passthrough d st H 323625 918 235491 _ ltac:(vm_compute;reflexivity) Q) as Y.
  pose proof (mux d st H 323623 325 168 32 57283 (node 57389) (node 323625) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) B F Y) as M.
  assert (G : PhysicalGuard.read d st 57390 (flag st 57283)).
  { apply (compute _ _ H 57390 1 309 37 (VExprBinOp VBinBOr (RV.lit 1 0) (node 57283)) _
      ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in B.
    rewrite B. destruct (flag st 57283);reflexivity. }
  pose proof (proj2 (mux d st H 323620 329 451 32 57390 (node 323623) (node 235491) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) G M Q)) as R.
  unfold word at 1. rewrite (WbBase.observed_pin _ _ _ _ _ R). destruct (flag st 57283);reflexivity.
Qed.
Lemma reset b x :
  PhysicalGuard.read d st 2 b -> good d st 32 (node 379608) x ->
  word st 323622 = (if b then word st 323620 else 0).
Proof.
  intros B X.
  pose proof (mux d st H 323621 334 13 32 2 (node 323620) (node 379608) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) B
    (PhysicalPc.get d st H 323620 32 329 451 ltac:(vm_compute;auto)) X) as U.
  assert (Z0 : good d st 32 (RV.lit 32 0) 0) by (split;[lia|reflexivity]).
  pose proof (proj2 (mux d st H 323622 339 171 32 2 (node 323621) (RV.lit 32 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) B U Z0)) as R.
  unfold word at 1. rewrite (WbBase.observed_pin _ _ _ _ _ R). destruct b;reflexivity.
Qed.
End Circuit.
Lemma step start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  (DutTrace.signal (env j) reset_n_id 1 1 -> valid old) -> valid st.
Proof.
  intros L old st K. destruct (DutEdge.at_edge _ _ _ _ L) as [p [P U]].
  pose proof (EdgeRetire.capture _ _ _ 235491 32 323622 848 850 339 171 P U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)) as C.
  fold old st in C. assert (W : word st 235491 = word old 323622) by (unfold word;rewrite C;reflexivity).
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [I D]]].
  assert (T : row_at inputs 7 1262 = Some (RV.Eqn 379608 32 false None (RV.resize 32 (RV.lit 1 0))))
    by (vm_compute;reflexivity).
  destruct (D _ _ _ T) as [v [Y V]].
  assert (X : good d old 32 (node 379608) v) by exact (conj Y (eq_trans (I _ _ _ T) V)).
  destruct (D _ _ _ Retire.reset_row) as [z [B Z]].
  change (0<=z<2) in B. change (sfind 2 (env j) = value 1 z) in Z.
  assert (R : rd d old 2 = value 1 z) by exact (eq_trans (I _ _ _ Retire.reset_row) Z).
  unfold valid. rewrite W. assert (z=0 \/ z=1) as [-> | ->] by lia.
  - rewrite (reset d old H false v R X). reflexivity.
  - specialize (K (conj B Z)). rewrite (reset d old H true v R X),(update d old H).
    destruct (flag old 57283) eqn:F;[|exact K]. rewrite (write_value d old H K F),<- Z.land_assoc. reflexivity.
Qed.
Theorem reachable start env snapshots j :
  DutTrace.legal start env snapshots (S j) -> valid (fst (snapshots (S j))).
Proof.
  induction j as [|j IH];intro L;apply (step _ _ _ _ L);intro R.
  - destruct L as (m & ins & outs & rows & M & I & O & V & B & X & A).
    discriminate (Retire.unique _ _ _ _ _ R X).
  - exact (IH (DutEdge.previous _ _ _ _ L)).
Qed.
End IrqDeleg.
