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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutLoadFetch HumaDutEdgeRetire.
From Huma Require Import HumaDutLoadCore HumaDutFetchLine HumaDutRobFlags HumaDutMemoryValid
  HumaDutCsrIrq HumaDutWalkBank2 HumaDutPriority HumaDutPc.
From Huma Require Import HumaDutFetchValid HumaDutWalkBank0 HumaDutWalkBank1.
From Huma Require Import HumaDutReadRoute HumaDutReadTree HumaDutArbBus.
Import LoadLogic.
From Huma Require Import HumaDutWalkNextBare HumaDutWalkNextBareIdle HumaDutStqWrite
  HumaDutPrfEdge HumaDutWalkNextBareMissMux HumaDutWalkNextBareMissStep HumaDutWalkNextBareMissTrace.
Import ArbBus StqWrite WalkMissMux.
From Huma Require Import HumaDutWalkNextIqPath HumaDutWalkNextIqPathStep HumaDutMatchFtqLogic.
Module WalkSaved.
Definition part n o := Wire n (Tap 329497 130 (Some o) 804 94).
Definition current :=
  Cat (Cat (part 1 129) (part 1 64))
    (Cat (Cat (part 32 97) (part 32 32)) (Cat (part 32 65) (part 32 0))).
Definition held := Cat (Wire 2 (Tap 234705 2 None 848 64))
  (Cat (Cat (Wire 32 (Tap 234702 32 None 848 61)) (Wire 32 (Tap 234701 32 None 848 60)))
       (Cat (Wire 32 (Tap 234704 32 None 848 63)) (Wire 32 (Tap 234703 32 None 848 62)))).
Definition slot_reg f :=
  match f with
  | WalkIqPath.Valid => Tap 234705 2 None 848 64
  | WalkIqPath.Addr1 => Tap 234702 32 None 848 61
  | WalkIqPath.Addr0 => Tap 234701 32 None 848 60
  | WalkIqPath.Data1 => Tap 234704 32 None 848 63
  | WalkIqPath.Data0 => Tap 234703 32 None 848 62
  end.
Definition inp f := Tap 329295 130 (Some (WalkIqPath.pos f)) 804 365.
Lemma layout : valid current /\ valid held.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma row f :
  Capture.ff (WalkIqPath.bits f) (slot_reg f) (inp f) /\
  field held (WalkIqPath.pos f) (WalkIqPath.bits f)=Some (Some (slot_reg f)).
Proof. destruct f;vm_compute;repeat constructor;discriminate. Qed.
Definition link x z :=
  cut x 129 1=cut z 129 1 /\ cut x 128 1=cut z 64 1 /\
  cut x 96 32=cut z 97 32 /\ cut x 64 32=cut z 32 32 /\
  cut x 32 32=cut z 65 32 /\ cut x 0 32=cut z 0 32.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma map_bits : link (val st current) (word st 329497).
Proof.
  unfold link. repeat split.
  - exact (slice d st current 129 1 (Some (Tap 329497 130 (Some 129) 804 94)) H (proj1 layout)
      ltac:(lia) ltac:(lia) ltac:(vm_compute;discriminate) eq_refl).
  - exact (slice d st current 128 1 (Some (Tap 329497 130 (Some 64) 804 94)) H (proj1 layout)
      ltac:(lia) ltac:(lia) ltac:(vm_compute;discriminate) eq_refl).
  - exact (slice d st current 96 32 (Some (Tap 329497 130 (Some 97) 804 94)) H (proj1 layout)
      ltac:(lia) ltac:(lia) ltac:(vm_compute;discriminate) eq_refl).
  - exact (slice d st current 64 32 (Some (Tap 329497 130 (Some 32) 804 94)) H (proj1 layout)
      ltac:(lia) ltac:(lia) ltac:(vm_compute;discriminate) eq_refl).
  - exact (slice d st current 32 32 (Some (Tap 329497 130 (Some 65) 804 94)) H (proj1 layout)
      ltac:(lia) ltac:(lia) ltac:(vm_compute;discriminate) eq_refl).
  - exact (slice d st current 0 32 (Some (Tap 329497 130 (Some 0) 804 94)) H (proj1 layout)
      ltac:(lia) ltac:(lia) ltac:(vm_compute;discriminate) eq_refl).
Qed.
Lemma choose k p n a q r : located q r a 1 ->
  row_at cells p n=Some (assignment k 130 (VExprCond (node a) (expr current) (expr held))) ->
  good d st 130 (node k) (if flag st a then val st current else val st held).
Proof.
  intros L T. exact (mux d st H k p n 130 a _ _ _ _ _ T ltac:(lia) (tap_bit _ _ H _ _ _ L)
    (evaluate _ _ _ H (proj1 layout)) (evaluate _ _ _ H (proj2 layout))).
Qed.
Lemma reply : word st 177166 = if flag st 158920 then val st current else val st held.
Proof.
  exact (MatchFtqBus.same _ _ _ _ _ (choose 177166 804 182 158920 14 166
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity))).
Qed.
Lemma save : flag st 177163 =
  (flag st 158920 && flag st 261672 && flag st 160120 && negb (flag st 160122) && negb (flag st 158782)).
Proof.
  pose proof (tap_bit _ _ H 158920 14 166 ltac:(vm_compute;auto)) as X158920.
  pose proof (tap_bit _ _ H 261672 866 1109 ltac:(vm_compute;auto)) as X261672.
  pose proof (CsrIrq.land _ _ H 177158 58 49 158920 261672 _ _ ltac:(vm_compute;reflexivity) X158920 X261672) as X177158.
  pose proof (tap_bit _ _ H 160120 455 305 ltac:(vm_compute;auto)) as X160120.
  pose proof (CsrIrq.land _ _ H 177159 457 164 177158 160120 _ _ ltac:(vm_compute;reflexivity) X177158 X160120) as X177159.
  pose proof (tap_bit _ _ H 160122 453 19 ltac:(vm_compute;auto)) as X160122.
  pose proof (WalkIdle.inv _ _ H 177160 455 309 160122 _ ltac:(vm_compute;reflexivity) X160122) as X177160.
  pose proof (CsrIrq.land _ _ H 177161 461 7 177159 177160 _ _ ltac:(vm_compute;reflexivity) X177159 X177160) as X177161.
  pose proof (tap_bit _ _ H 158782 57 319 ltac:(vm_compute;auto)) as X158782.
  pose proof (WalkIdle.inv _ _ H 177162 96 134 158782 _ ltac:(vm_compute;reflexivity) X158782) as X177162.
  pose proof (CsrIrq.land _ _ H 177163 464 814 177161 177162 _ _ ltac:(vm_compute;reflexivity) X177161 X177162) as X177163.

  exact (ReadRoute.bit_value _ _ _ _ X177163).
Qed.
Lemma load : routed d st -> rd d st 2 = value 1 1 ->
  word st 329295 = if flag st 177163 then val st current else val st held.
Proof.
  intros U Z0.
  destruct (choose 329293 804 183 177163 464 814 ltac:(vm_compute;auto)
    ltac:(vm_compute;reflexivity)) as [B X].
  pose proof (mux_value d st H 329294 130 804 277 (node 2) 329293 381312 _
    ltac:(vm_compute;reflexivity) ltac:(lia) B Z0 X
    (U 381312 8%nat 716%nat ltac:(vm_compute;reflexivity))) as R.
  assert (Y:good d st 130 (RV.lit 130 0) 0) by (split;[cbn;lia|reflexivity]).
  exact (MatchFtqBus.same _ _ _ _ _ (mux d st H 329295 804 365 130 2 (node 329294)
    (RV.lit 130 0) true _ _ ltac:(vm_compute;reflexivity) ltac:(lia) Z0 (conj B R) Y)).
Qed.
End Run.
Lemma next st after : PrfEdge.timing st after ->
  (exists d, observed d after) ->
  val after held = if flag st 177163 then val st current else val st held.
Proof.
  intros (d & a & H & U & Z0 & J & D) [d' H'].
  rewrite <- (load _ _ H U Z0).
  assert (X:0<=val after held<2^130) by exact (proj1 (evaluate d' after held H' (proj2 layout))).
  pose proof (proj1 (PhysicalPc.get _ _ H 329295 130 804 365 ltac:(vm_compute;auto))) as Y.
  assert (T:cut (val after held) 0 130=cut (word st 329295) 0 130).
  { apply WalkIqPathStep.join_all. intro f.
    destruct (row f) as [A B]. pose proof (WalkIqPath.range f) as R.
    pose proof (slice d' after held _ _ _ H' (proj2 layout) (proj1 (proj2 R)) (proj1 R)
      (proj2 (proj2 R)) B) as C.
    pose proof (Capture.capture _ _ _ J D _ _ _ A) as W.
    refine (eq_trans C _). destruct f;exact W. }
  rewrite !cut_zero,(Z.mod_small _ _ X),(Z.mod_small _ _ Y) in T by lia. exact T.
Qed.
End WalkSaved.
