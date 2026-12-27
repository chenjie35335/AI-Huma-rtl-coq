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
From Huma Require Import HumaDutRobDone HumaDutRobDoneCursor HumaDutRobDonePort
 HumaDutRobDoneIndex HumaDutRobDoneUnpack HumaDutSqNextEntries HumaDutSqNextRot.
Module RobPhysical.
Definition index st i := RobPort.address (RobCursor.head st) i.
Definition entry st n := SqNextEntries.entry st (n mod 8) (n/8).
Theorem read d st i : observed d st -> RobCursor.valid st -> (i<8)%nat ->
  word st (Dest.row i) = entry st (index st i).
Proof.
  intros H V I. destruct (RobPort.coordinates st i V I) as [A [B [L [X Y]]]].
  unfold entry,index. rewrite X,Y. apply (SqNextRot.selected _ _ _ _ _ H I B L).
  - intros j J. exact (RobPort.col_exact st i j V I J).
  - intros j J. exact (RobPort.line_exact d st _ j H V B).
Qed.
Theorem pending d st i : observed d st -> RobCursor.valid st -> (i<8)%nat ->
  Done.pending st i = RobIndex.phy_pending st (index st i).
Proof.
  intros H V I. change (bitSlice (word st (Dest.row i)) 16 19 =
    RobIndex.phy_pending st (index st i)).
  rewrite (read _ _ _ H V I).
  exact (RobUnpack.pending_leaf d st _ H (proj1 (RobPort.coordinates st i V I))).
Qed.
Lemma in_range d st i : observed d st -> EdgeRetire.rob_valid st i = 1 -> (i<8)%nat.
Proof.
  intros H Mask. destruct (Frame.typed d st H 296 549 58583 8 ltac:(vm_compute;auto))
    as [_ [x [R X]]].
  unfold EdgeRetire.rob_valid,word in Mask. rewrite X in Mask.
  change (bitSlice x (Z.of_nat i) (Z.of_nat i+1)=1) in Mask.
  apply Z.eqb_eq in Mask. rewrite Reclaim.extract in Mask by lia.
  destruct (Nat.lt_ge_cases i 8);[assumption|].
  rewrite <- (Z.mod_small x _ R), Z.mod_pow2_bits_high in Mask by lia. discriminate.
Qed.
Definition permission st i :=
  (i<8)%nat /\ RobCursor.valid st /\ RobDone.permission st i /\
  forall k, (k<=i)%nat ->
    (index st k < 128)%nat /\
    word st (Dest.row k) = entry st (index st k) /\
    (CsrIrq.taken st = false -> RobIndex.phy_pending st (index st k) = 0).
Theorem event start env snapshots j i :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots j) in
  Priority.event (env j) (env (S j)) st i -> permission st i.
Proof.
  intros L st V. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
  pose proof (in_range d st i H (proj2 (proj2 V))) as I.
  pose proof (RobCursor.event _ _ _ _ _ L V) as C.
  pose proof (RobDone.event _ _ _ _ _ L V) as P.
  split;[exact I|]. split;[exact C|]. split;[exact P|].
  intros k K. assert (A:(k<8)%nat) by lia.
  split;[exact (proj1 (RobPort.coordinates _ _ C A))|].
  split; [exact (read d st k H C A)|]. intro IRQ.
  rewrite <- (pending d st k H C A).
  exact (proj2 (proj1 (proj2 (proj2 (proj2 P))) IRQ k K)).
Qed.
End RobPhysical.
