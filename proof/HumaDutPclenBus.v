From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutStqPack HumaDutLoadCore.
Import StqPack.
From Huma Require Import HumaDutMatchPort HumaDutPclenBank HumaDutNpc HumaDutMatchFtqRead HumaDutStq.
Import MatchPort PclenBank MatchFtqRead.
From Huma Require Import HumaDutPclenRead HumaDutStqUpdate HumaDutMatchFtqLatch.
From Huma Require Import HumaDutMatchFtqLogic HumaDutMatchFtqMask HumaDutLoadAddress HumaDutPclenLatch.
Import LoadLogic MatchFtqBus.
Module PclenBus.
Definition bitmap st := word st 131563.
Definition packet := (join 8 4 (join 4 2 (join 2 1 (node 173594) (node 173584)) (join 2 1 (node 173573) (node 173563))) (join 4 2 (join 2 1 (node 173552) (node 173542)) (join 2 1 (node 173531) (node 173521)))).
Definition payload st := (parts (parts (parts (word st 173594) (word st 173584) 1 1) (parts (word st 173573) (word st 173563) 1 1) 2 2) (parts (parts (word st 173552) (word st 173542) 1 1) (parts (word st 173531) (word st 173521) 1 1) 2 2) 4 4).
Fixpoint width (n:nat) := match n with O=>8 | S m => width m + width m end.
Fixpoint fanout (n:nat) := match n with O=>packet | S m =>
  join (width n) (width m) (fanout m) (fanout m) end.
Fixpoint copies x (n:nat) := match n with O=>x | S m =>
  parts (copies x m) (copies x m) (width m) (width m) end.
Definition write_bus := VExprBinOp VBinBOr
  (VExprBinOp VBinBAnd (node 131563) (fanout 6))
  (VExprBinOp VBinBAnd (VExprUniOp VUniNeg (node 131563)) (expr array)).
Lemma circuit : row_at cells 131 140 = Some (assignment 131566 512 write_bus).
Proof. vm_compute. reflexivity. Qed.
Lemma latch : row_at cells 364 0 =
  Some (assignment 332179 512 (VExprCond (node 108082) (node 131566) (expr array))).
Proof. vm_compute. reflexivity. Qed.
Local Opaque array.
Definition updated st := Z.lor (Z.land (bitmap st) (copies (payload st) 6))
  (Z.land (2^512-1-bitmap st) (pack st array)).
Definition data st := if enabled st then updated st else pack st array.
Section Check.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st).
Lemma contents t : ok t -> G (size t) (expr t) (pack st t).
Proof.
  induction t as [k w|a A b B];intro T;cbn [size expr pack].
  - destruct (known _ _ T) as [W [p [n P]]].
    exact (good_tap d st H w (Tap k w None p n) W (conj P eq_refl)).
  - destruct (divide _ _ T) as [X [Y L]].
    exact (LoadAddress.combine d st _ _ _ _ _ _ (positive _ X)
      (conj (positive _ Y) L) (A X) (B Y)).
Qed.
Lemma outputs n : width n < 2^32 ->
  G (width n) (fanout n) (copies (payload st) n).
Proof.
  assert (P:forall n, 0 < width n) by (intro m;induction m;cbn [width];lia).
  induction n;cbn [width fanout copies];intro W.
  - unfold packet,payload.
    pose proof (good_tap _ _ H 1 (Tap 173594 1 None 129 857) ltac:(lia) ltac:(vm_compute;auto)) as T0.
    pose proof (good_tap _ _ H 1 (Tap 173584 1 None 129 853) ltac:(lia) ltac:(vm_compute;auto)) as T1.
    pose proof (good_tap _ _ H 1 (Tap 173573 1 None 129 849) ltac:(lia) ltac:(vm_compute;auto)) as T2.
    pose proof (good_tap _ _ H 1 (Tap 173563 1 None 129 845) ltac:(lia) ltac:(vm_compute;auto)) as T3.
    pose proof (good_tap _ _ H 1 (Tap 173552 1 None 129 841) ltac:(lia) ltac:(vm_compute;auto)) as T4.
    pose proof (good_tap _ _ H 1 (Tap 173542 1 None 129 837) ltac:(lia) ltac:(vm_compute;auto)) as T5.
    pose proof (good_tap _ _ H 1 (Tap 173531 1 None 129 833) ltac:(lia) ltac:(vm_compute;auto)) as T6.
    pose proof (good_tap _ _ H 1 (Tap 173521 1 None 129 829) ltac:(lia) ltac:(vm_compute;auto)) as T7.
    assert (C:forall w, 0<w<2^32 -> forall a b x y,
      G w a x -> G w b y -> G (w+w) (join (w+w) w a b) (parts x y w w)).
    { intros. eapply LoadAddress.combine;eauto;lia. }
    exact (C 4 ltac:(lia) _ _ _ _
      (C 2 ltac:(lia) _ _ _ _ (C 1 ltac:(lia) _ _ _ _ T0 T1) (C 1 ltac:(lia) _ _ _ _ T2 T3))
      (C 2 ltac:(lia) _ _ _ _ (C 1 ltac:(lia) _ _ _ _ T4 T5) (C 1 ltac:(lia) _ _ _ _ T6 T7))).
  - specialize (P n). specialize (IHn ltac:(lia)).
    exact (LoadAddress.combine d st (width n) (width n) _ _ _ _ P ltac:(lia) IHn IHn).
Qed.
Local Notation V := (good d st 512).
Theorem bus : word st 332179 = data st.
Proof.
  pose proof (contents _ registers) as C. rewrite total in C.
  pose proof (good_tap _ _ H 512 (Tap 131563 512 None 109 922) ltac:(lia) ltac:(vm_compute;auto)) as M.
  change (V (node 131563) (bitmap st)) in M.
  pose proof (outputs 6 ltac:(vm_compute;reflexivity)) as D.
  assert (W:0<512) by lia.
  pose proof (wiring d st H _ _ _ _ _ _ circuit ltac:(lia)
    (set_bits d st 512 W _ _ _ _ (clear_bits d st 512 W _ _ _ _ M D) (clear_bits d st 512 W _ _ _ _ (invert d st 512 _ _ M) C))) as B.
  exact (same d st _ _ _ (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ latch ltac:(lia)
    (tap_bit d st H 108082 360 183 ltac:(vm_compute;auto)) B C)).
Qed.
End Check.
End PclenBus.
