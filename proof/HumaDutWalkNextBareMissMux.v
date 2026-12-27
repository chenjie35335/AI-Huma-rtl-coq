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
From Huma Require Import HumaDutWalkNextBare HumaDutWalkNextBareIdle HumaDutStqWrite.
Module WalkMissMux.
Import ArbBus StqWrite.
Definition yes159063 := (Cat (Wire 1 (Tap 261672 1 None 866 1109))
   (Cat (Cat (Cat (Wire 32 (Tap 261671 32 None 866 1108))
   (Wire 1 (Tap 261660 1 None 866 1097)))
   (Cat (Wire 9 (Tap 330822 9 None 482 379))
   (Wire 16 (Tap 261661 16 None 866 1098))))
   (Cat (Cat (Wire 16 (Tap 261659 16 None 866 1096))
   (Wire 7 (Tap 330823 7 None 482 380)))
   (Cat (Wire 20 (Tap 330824 20 None 464 824))
   (Wire 3 (Tap 261670 3 None 866 1107)))))).
Definition no159063 := (Cat (Cat (Cat (Wire 1 (Tap 261672 1 None 866 1109))
   (Wire 32 (Tap 261671 32 None 866 1108)))
   (Cat (Wire 1 (Tap 261660 1 None 866 1097))
   (Wire 4 (Tap 330797 4 None 191 109))))
   (Cat (Cat (Wire 4 (Tap 261662 4 None 866 1099))
   (Wire 40 (Tap 330798 40 None 217 184)))
   (Cat (Wire 20 (Tap 261664 20 None 866 1101))
   (Wire 3 (Tap 330808 3 None 365 302))))).
Lemma checked159063 : valid yes159063 /\ valid no159063 /\
  row_at cells 483 718 = Some (assignment 159063 105 (VExprCond (node 158920) (expr yes159063) (expr no159063))).
Proof. vm_compute;repeat constructor;discriminate. Qed.
Definition yes159067 := (Cat (Cat (Cat (Zero 1)
   (Wire 32 (Tap 261671 32 None 866 1108)))
   (Cat (Wire 1 (Tap 158999 1 None 156 331))
   (Wire 3 (Tap 330675 3 None 131 186))))
   (Cat (Cat (Cat (Wire 1 (Tap 330679 1 None 131 187))
   (Wire 4 (Tap 261662 4 None 866 1099)))
   (Cat (Wire 1 (Tap 330683 1 None 131 188))
   (Wire 16 (Tap 158989 16 None 162 390))))
   (Cat (Cat (Wire 16 (Tap 158992 16 None 162 391))
   (Wire 7 (Tap 330684 7 None 96 182)))
   (Cat (Wire 20 (Tap 261664 20 None 866 1101))
   (Wire 3 (Tap 261670 3 None 866 1107)))))).
Definition no159067 := (Cat (Cat (Wire 1 (Tap 330792 1 None 502 130))
   (Wire 32 (Tap 330793 32 None 500 360)))
   (Cat (Cat (Wire 1 (Tap 330791 1 None 503 619))
   (Wire 9 (Tap 159063 105 (Some 62) 483 718)))
   (Cat (Wire 32 (Tap 330608 32 None 485 2))
   (Wire 30 (Tap 159063 105 (Some 0) 483 718))))).
Lemma checked159067 : valid yes159067 /\ valid no159067 /\
  row_at cells 504 366 = Some (assignment 159067 105 (VExprCond (node 158782) (expr yes159067) (expr no159067))).
Proof. vm_compute;repeat constructor;discriminate. Qed.
Definition yes159068 := (Cat (Cat (Zero 1)
   (Cat (Wire 32 (Tap 159067 105 (Some 72) 504 366))
   (Wire 1 (Tap 159062 1 None 531 493))))
   (Cat (Cat (Cat (Wire 3 (Tap 330611 3 None 525 157))
   (Wire 1 (Tap 330615 1 None 525 158)))
   (Cat (Wire 4 (Tap 159067 105 (Some 63) 504 366))
   (Wire 1 (Tap 330619 1 None 525 159))))
   (Cat (Cat (Wire 16 (Tap 159052 16 None 540 453))
   (Wire 16 (Tap 159055 16 None 540 454)))
   (Cat (Wire 7 (Tap 330620 7 None 508 721))
   (Wire 23 (Tap 159067 105 (Some 0) 504 366)))))).
Definition no159068 := (Wire 105 (Tap 159067 105 None 504 366)).
Lemma checked159068 : valid yes159068 /\ valid no159068 /\
  row_at cells 543 771 = Some (assignment 159068 105 (VExprCond (node 158767) (expr yes159068) (expr no159068))).
Proof. vm_compute;repeat constructor;discriminate. Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma pack_mux k p n a (x:bool) t f :
  valid t /\ valid f /\
  row_at cells p n = Some (assignment k 105 (VExprCond (node a) (expr t) (expr f))) ->
  width t = 105 -> width f = 105 -> PhysicalGuard.read d st a x ->
  word st k = if x then val st t else val st f.
Proof.
  intros (T & F & R) W U A.
  pose proof (evaluate _ _ _ H T) as X. pose proof (evaluate _ _ _ H F) as Y.
  rewrite W in X. rewrite U in Y.
  assert (L:located p n k 105) by (unfold located;rewrite R;split;reflexivity).
  exact (WalkBare.measured _ _ H _ _ _ _ _ L (mux d st H k p n 105 a _ _ _ _ _ R ltac:(lia) A X Y)).
Qed.
Lemma run : flag st 158782 = false -> flag st 158767 = false ->
  cut (word st 159068) 72 32 = word st 330793 /\
  cut (word st 159068) 3 20 = if flag st 158920 then word st 330824 else word st 261664.
Proof.
  intros K I.
  pose proof (pack_mux 159068 543 771 158767 _ _ _ checked159068 eq_refl eq_refl
    (tap_bit _ _ H 158767 361 13 ltac:(vm_compute;auto))) as A.
  pose proof (pack_mux 159067 504 366 158782 _ _ _ checked159067 eq_refl eq_refl
    (tap_bit _ _ H 158782 57 319 ltac:(vm_compute;auto))) as B.
  pose proof (pack_mux 159063 483 718 158920 _ _ _ checked159063 eq_refl eq_refl
    (tap_bit _ _ H 158920 14 166 ltac:(vm_compute;auto))) as C.
  rewrite I in A. rewrite K in B. change (word st 159068 = word st 159067) in A.
  change (word st 159067 = val st no159067) in B.
  rewrite A,B. split.
  - exact (slice _ _ no159067 72 32 (Some (Tap 330793 32 None 500 360))
      H (proj1 (proj2 checked159067)) ltac:(lia) ltac:(lia) ltac:(vm_compute;discriminate) eq_refl).
  - assert (E : cut (val st no159067) 0 30 = cut (word st 159063) 0 30).
    { exact (slice _ _ no159067 0 30 (Some (Tap 159063 105 (Some 0) 483 718))
        H (proj1 (proj2 checked159067)) ltac:(lia) ltac:(lia) ltac:(vm_compute;discriminate) eq_refl). }
    assert (D : forall x, cut x 3 20 = cut (cut x 0 30) 3 20).
    { intro x. rewrite cut_zero by lia. unfold cut. rewrite !bitSlice_alt by lia. unfold bitSlice'.
      apply Z.bits_inj'. intros i J. destruct (Z.lt_ge_cases i 20).
      - rewrite !Z.mod_pow2_bits_low, <- !Z.shiftr_div_pow2, !Z.shiftr_spec, Z.mod_pow2_bits_low by lia. reflexivity.
      - rewrite !Z.mod_pow2_bits_high by lia. reflexivity. }
    rewrite D,E,<-D,C. destruct (flag st 158920).
    + exact (slice _ _ yes159063 3 20 (Some (Tap 330824 20 None 464 824))
        H (proj1 checked159063) ltac:(lia) ltac:(lia) ltac:(vm_compute;discriminate) eq_refl).
    + exact (slice _ _ no159063 3 20 (Some (Tap 261664 20 None 866 1101))
        H (proj1 (proj2 checked159063)) ltac:(lia) ltac:(lia) ltac:(vm_compute;discriminate) eq_refl).
Qed.
End Run.
End WalkMissMux.
