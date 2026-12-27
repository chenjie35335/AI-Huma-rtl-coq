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
From Huma Require Import HumaDutRobDoneSpan HumaDutRobDoneOccupancy HumaDutWbBase.
Module RobTally.
Definition offer st := RobSpan.fire (word st 235779).
Definition send := [223706;223729;223748;223767;223786;223807;223826;223847].
Definition take st i := flag st (nth i send 0) && flag st 58665.
Fixpoint tally (f:nat -> bool) (n:nat) :=
  match n with O => 0 | S i => tally f i + Z.b2z (f i) end.
Lemma range f i : 0<=tally f i<=Z.of_nat i.
Proof.
  induction i; [cbn;lia|]. cbn [tally]. destruct (f i);cbn [Z.b2z];lia.
Qed.
Definition raw i := tap_expr 1 (Tap 235779 8 (Some (Z.of_nat i)) 848 1138).
Definition send1 k := join 4 1 (RV.lit 3 0) (node k).
Definition plus a b := VExprBinOp VBinAdd a (node b).
Section Circuit.
Variables d st:State.
Hypothesis H : observed d st.
Local Notation E := (ev d st).
Local Notation G := (good d st).
Local Notation B := (PhysicalGuard.read d st).
Lemma offered i : (i<8)%nat -> E (raw i) = value 1 (Z.b2z (offer st i)).
Proof.
  intro I. assert (P:proper 1 (Tap 235779 8 (Some (Z.of_nat i)) 848 1138)).
  { split;[vm_compute;auto|cbn [offset size];lia]. }
  destruct (good_tap d st H 1 _ ltac:(lia) P) as [R T].
  change (0<=bitSlice (word st 235779) (Z.of_nat i) (Z.of_nat i+1)<2) in R.
  unfold offer,RobSpan.fire. rewrite <- Reclaim.extract by lia.
  assert (X:Z.b2z (bitSlice (word st 235779) (Z.of_nat i) (Z.of_nat i+1) =? 1) =
    bitSlice (word st 235779) (Z.of_nat i) (Z.of_nat i+1)).
  { destruct (Z.eq_dec (bitSlice (word st 235779) (Z.of_nat i) (Z.of_nat i+1)) 1) as [->|N]; [reflexivity|].
    replace (bitSlice (word st 235779) (Z.of_nat i) (Z.of_nat i+1)) with 0 by lia. reflexivity. }
  rewrite X. exact T.
Qed.
Lemma offer_node i k n : (i<8)%nat ->
  row_at cells 2 n = Some (assignment k 32 (VExprCond (raw i) (RV.lit 32 1) (RV.lit 32 0))) ->
  G 32 (node k) (Z.b2z (offer st i)).
Proof.
  intros I T. split; [destruct (offer st i);cbn;lia|].
  apply (compute _ _ H _ _ _ _ _ _ T). unfold ev,RV.resize,RV.cast. cbn [evalExpr].
  pose proof (offered _ I) as A. unfold ev in A. rewrite A. destruct (offer st i);reflexivity.
Qed.
Lemma take_node i k p n q r :
  located q r (nth i send 0) 1 ->
  row_at cells p n = Some (assignment k 4
    (VExprBinOp VBinBAnd (send1 (nth i send 0)) (send1 58665))) ->
  G 4 (node k) (Z.b2z (take st i)).
Proof.
  intros L T. split; [destruct (take st i);cbn;lia|].
  apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,RV.resize,RV.cast,send1,join,node. cbn [evalExpr sfbits].
  pose proof (tap_bit _ _ H _ _ _ L) as A.
  pose proof (tap_bit _ _ H 58665 8 987 ltac:(vm_compute;auto)) as D.
  unfold PhysicalGuard.read in A,D. rewrite A,D.
  unfold take. destruct (flag st (nth i send 0)), (flag st 58665);reflexivity.
Qed.
Lemma sum f i a b k p n w : (i<8)%nat -> 4<=w ->
  row_at cells p n = Some (assignment k w (plus a b)) ->
  G w a (tally f i) -> G w (node b) (Z.b2z (f i)) ->
  G w (node k) (tally f (S i)).
Proof.
  intros I W T [X A] [Y V].
  assert (L:0<=tally f (S i)<2^w).
  { pose proof (range f (S i)).
    pose proof (Z.pow_le_mono_r 2 4 w ltac:(lia) W). lia. }
  split; [exact L|]. apply (compute _ _ H _ _ _ _ _ _ T). apply resize_same;[lia|exact L|].
  unfold ev,plus. cbn [evalExpr]. unfold ev in A,V. rewrite A,V.
  change (Sret (HMapBits (szBAdd (Build_SZ (tally f i) w false)
    (Build_SZ (Z.b2z (f i)) w false))) = value w (tally f (S i))).
  unfold szBAdd,szBin,szNorm,szNormZ. cbn [zof szof snof]. rewrite Z.max_id.
  rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ Y).
  reflexivity.
Qed.
Lemma incoming : RobOccupancy.incoming st = tally (take st) 8.
Proof.
  pose proof (sum (take st) 0 (RV.lit 4 0) 58666 58667 444 14 4 ltac:(lia)
    ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(split;[cbn;lia|reflexivity])
    (take_node 0 58666 440 588 436 949 ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity))) as S0.
  pose proof (sum (take st) 1 (node 58667) 58668 58669 456 874 4 ltac:(lia)
    ltac:(lia) ltac:(vm_compute;reflexivity) S0
    (take_node 1 58668 455 272 453 8 ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity))) as S1.
  pose proof (sum (take st) 2 (node 58669) 58670 58671 459 55 4 ltac:(lia)
    ltac:(lia) ltac:(vm_compute;reflexivity) S1
    (take_node 2 58670 457 3 455 297 ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity))) as S2.
  pose proof (sum (take st) 3 (node 58671) 58672 58673 463 355 4 ltac:(lia)
    ltac:(lia) ltac:(vm_compute;reflexivity) S2
    (take_node 3 58672 457 29 455 298 ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity))) as S3.
  pose proof (sum (take st) 4 (node 58673) 58675 58676 465 223 4 ltac:(lia)
    ltac:(lia) ltac:(vm_compute;reflexivity) S3
    (take_node 4 58675 457 55 455 299 ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity))) as S4.
  pose proof (sum (take st) 5 (node 58676) 58677 58678 468 11 4 ltac:(lia)
    ltac:(lia) ltac:(vm_compute;reflexivity) S4
    (take_node 5 58677 457 81 455 300 ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity))) as S5.
  pose proof (sum (take st) 6 (node 58678) 58679 58680 471 65 4 ltac:(lia)
    ltac:(lia) ltac:(vm_compute;reflexivity) S5
    (take_node 6 58679 457 107 455 301 ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity))) as S6.
  pose proof (sum (take st) 7 (node 58680) 58681 58682 473 322 4 ltac:(lia)
    ltac:(lia) ltac:(vm_compute;reflexivity) S6
    (take_node 7 58681 457 133 455 302 ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity))) as S7.
  unfold RobOccupancy.incoming,word. rewrite (WbBase.observed_pin d st 58682 4 _ (proj2 S7)).
  reflexivity.
Qed.
End Circuit.
End RobTally.
