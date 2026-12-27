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
Module WalkPhase.
Definition active x := x<>0 /\ x<>4.
Definition phase st := word st 261673.
Definition ctrl st := cut (word st 159068) 68 3.
Lemma nested x o w i n : 0<=o -> 0<=i -> 0<n -> i+n<=w ->
  cut (cut x o w) i n = cut x (o+i) n.
Proof.
  intros O I N W. unfold cut. rewrite !bitSlice_alt by lia. unfold bitSlice'.
  replace (o+w-o) with w by lia. replace (i+n-i) with n by lia.
  replace (o+i+n-(o+i)) with n by lia.
  apply Z.bits_inj'. intros j J. destruct (Z.lt_ge_cases j n).
  - rewrite !Z.mod_pow2_bits_low, <- !Z.shiftr_div_pow2, !Z.shiftr_spec,
      Z.mod_pow2_bits_low, Z.shiftr_spec by lia.
    replace (j+i+o) with (j+(o+i)) by lia. reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma branches :
  ctrl st =
    if flag st 158767 then word st 330611 else
    if flag st 158782 then word st 330675 else
    if flag st 158920 then cut (word st 330822) 6 3 else cut (word st 330797) 1 3.
Proof.
  pose proof (pack_mux _ _ H 159068 543 771 158767 _ _ _ checked159068 eq_refl eq_refl
    (tap_bit _ _ H 158767 361 13 ltac:(vm_compute;auto))) as A.
  pose proof (pack_mux _ _ H 159067 504 366 158782 _ _ _ checked159067 eq_refl eq_refl
    (tap_bit _ _ H 158782 57 319 ltac:(vm_compute;auto))) as B.
  pose proof (pack_mux _ _ H 159063 483 718 158920 _ _ _ checked159063 eq_refl eq_refl
    (tap_bit _ _ H 158920 14 166 ltac:(vm_compute;auto))) as C.
  unfold ctrl. rewrite A. destruct (flag st 158767).
  - exact (slice _ _ yes159068 68 3 (Some (Tap 330611 3 None 525 157))
       H (proj1 checked159068) ltac:(lia) ltac:(lia) ltac:(vm_compute;discriminate) eq_refl).
  - change (val st no159068) with (word st 159067). rewrite B. destruct (flag st 158782).
    + exact (slice _ _ yes159067 68 3 (Some (Tap 330675 3 None 131 186))
       H (proj1 checked159067) ltac:(lia) ltac:(lia) ltac:(vm_compute;discriminate) eq_refl).
    + assert (D:cut (val st no159067) 62 9 = cut (word st 159063) 62 9).
      { exact (slice _ _ no159067 62 9 (Some (Tap 159063 105 (Some 62) 483 718))
         H (proj1 (proj2 checked159067)) ltac:(lia) ltac:(lia) ltac:(vm_compute;discriminate) eq_refl). }
      replace 68 with (62+6) by reflexivity.
      rewrite <- (nested _ 62 9 6 3) by lia. rewrite D,nested,C by lia.
      destruct (flag st 158920).
      * assert (E:cut (val st yes159063) 62 9 = word st 330822).
        { exact (slice _ _ yes159063 62 9 (Some (Tap 330822 9 None 482 379))
           H (proj1 checked159063) ltac:(lia) ltac:(lia) ltac:(vm_compute;discriminate) eq_refl). }
        rewrite <- E,nested by lia. reflexivity.
      * assert (E:cut (val st no159063) 67 4 = word st 330797).
        { exact (slice _ _ no159063 67 4 (Some (Tap 330797 4 None 191 109))
           H (proj1 (proj2 checked159063)) ltac:(lia) ltac:(lia) ltac:(vm_compute;discriminate) eq_refl). }
        rewrite <- E,nested by lia. reflexivity.
Qed.
Lemma req : flag st 158782=false -> flag st 158767=false ->
  cut (word st 159068) 104 1 = word st 330792.
Proof.
  intros K I.
  pose proof (pack_mux _ _ H 159068 543 771 158767 _ _ _ checked159068 eq_refl eq_refl
    (tap_bit _ _ H 158767 361 13 ltac:(vm_compute;auto))) as A.
  pose proof (pack_mux _ _ H 159067 504 366 158782 _ _ _ checked159067 eq_refl eq_refl
    (tap_bit _ _ H 158782 57 319 ltac:(vm_compute;auto))) as B.
  rewrite I in A. rewrite K in B. change (word st 159068 = word st 159067) in A.
  rewrite A,B. exact (slice _ _ no159067 104 1 (Some (Tap 330792 1 None 502 130))
    H (proj1 (proj2 checked159067)) ltac:(lia) ltac:(lia) ltac:(vm_compute;discriminate) eq_refl).
Qed.
End Run.
End WalkPhase.
