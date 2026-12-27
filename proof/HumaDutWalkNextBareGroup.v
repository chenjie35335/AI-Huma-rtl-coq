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
From Huma Require Import HumaDutWalkNextBarePhase.
Module WalkGroup.
Definition group := (Cat (Cat (Cat (Wire 32 (Tap 160128 32 None 483 720))
    (Wire 20 (Tap 177165 20 None 464 823)))
    (Cat (Wire 1 (Tap 159122 1 None 482 381))
    (Wire 1 (Tap 160210 1 None 483 728))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 160199 1 None 483 727))
    (Wire 1 (Tap 160188 1 None 483 726)))
    (Cat (Wire 1 (Tap 160178 1 None 483 725))
    (Wire 1 (Tap 160165 1 None 483 724))))
    (Cat (Cat (Wire 1 (Tap 160154 1 None 483 723))
    (Wire 1 (Tap 160144 1 None 483 722)))
    (Cat (Wire 1 (Tap 160133 1 None 483 721))
    (Wire 32 (Tap 160217 32 None 504 364)))))
    (Cat (Cat (Cat (Wire 32 (Tap 160205 32 None 504 363))
    (Wire 32 (Tap 160194 32 None 504 362)))
    (Cat (Wire 32 (Tap 160184 32 None 504 361))
    (Wire 32 (Tap 160173 32 None 504 360))))
    (Cat (Cat (Wire 32 (Tap 160160 32 None 504 359))
    (Wire 32 (Tap 160150 32 None 504 358)))
    (Cat (Wire 32 (Tap 160139 32 None 504 357))
    (Wire 130 (Tap 177166 130 None 804 182))))))).

Definition source st := word st 396256.
Lemma layout : valid group /\ row_at outputs 1 11 = Some (assignment 396256 447 (expr group)).
Proof. vm_compute;repeat constructor;discriminate. Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma signal : source st = val st group.
Proof.
  destruct layout as [V T]. destruct (evaluate d st _ H V) as [B X].
  pose proof (NS.driver_value _ _ _ _ _ _ _ (expose _ _ H) T eq_refl (output_decl _ _ H _ _ _ T)
     (resize_same _ _ 447 _ _ ltac:(lia) B X)) as Y.
  change (sfind 396256 st = value 447 (val st group)) in Y.
  unfold source,word. rewrite Y. reflexivity.
Qed.
Lemma fields : cut (source st) 415 32 = word st 160128 /\
  cut (source st) 395 20 = word st 177165 /\ cut (source st) 394 1 = word st 159122 /\
  cut (source st) 0 130 = word st 177166.
Proof.
  rewrite signal. repeat split.
  - exact (slice _ _ group 415 32 (Some (Tap 160128 32 None 483 720))
      H (proj1 layout) ltac:(lia) ltac:(lia) ltac:(vm_compute;discriminate) eq_refl).
  - exact (slice _ _ group 395 20 (Some (Tap 177165 20 None 464 823))
      H (proj1 layout) ltac:(lia) ltac:(lia) ltac:(vm_compute;discriminate) eq_refl).
  - exact (slice _ _ group 394 1 (Some (Tap 159122 1 None 482 381))
      H (proj1 layout) ltac:(lia) ltac:(lia) ltac:(vm_compute;discriminate) eq_refl).
  - exact (slice _ _ group 0 130 (Some (Tap 177166 130 None 804 182))
      H (proj1 layout) ltac:(lia) ltac:(lia) ltac:(vm_compute;discriminate) eq_refl).
Qed.
Definition lane i := nth i [160133;160144;160154;160165;160178;160188;160199;160210] 0.
Definition other i := nth i [160132;160143;160153;160164;160177;160187;160198;160209] 0.
Definition lane_tap i := Tap (lane i) 1 None 483 (721+i).
Definition cert i :=
  field group (386+Z.of_nat i) 1 = Some (Some (lane_tap i)) /\
  row_at cells 483 (721+i) = Some (eqn (lane i) (VExprBinOp VBinLAnd (node 159120) (node (other i)))) /\
  exists p n, located p n (other i) 1.
Lemma live i : (i<8)%nat -> cert i ->
  cut (source st) (386+Z.of_nat i) 1=1 -> flag st 159120=true.
Proof.
  intros I (L & R & p & n & B) T.
  pose proof (slice _ _ group (386+Z.of_nat i) 1 (Some (lane_tap i)) H (proj1 layout)
    ltac:(lia) ltac:(lia) ltac:(change (386 + Z.of_nat i + 1 <= 447);lia) L) as X.
  rewrite signal,X in T. change (word st (lane i)=1) in T.
  pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ R
     (tap_bit _ _ H 159120 482 383 ltac:(vm_compute;auto)) (tap_bit _ _ H _ _ _ B)) as E.
  assert (F:flag st (lane i)=true) by (unfold flag;now apply Z.eqb_eq).
  rewrite (ReadRoute.bit_value _ _ _ _ E) in F. exact (proj1 (proj1 (andb_true_iff _ _) F)).
Qed.
Lemma checks i : (i<8)%nat -> cert i.
Proof.
  intro I. assert (C : field group (386+Z.of_nat i) 1 = Some (Some (lane_tap i)) /\
    row_at cells 483 (721+i) = Some (eqn (lane i) (VExprBinOp VBinLAnd (node 159120) (node (other i)))) /\
    located 471 (374+i) (other i) 1).
  { do 8 (destruct i;[vm_compute;repeat constructor|]);lia. }
  destruct C as [X [Y Z0]]. refine (conj X (conj Y _)). exists 471%nat,(374+i)%nat. exact Z0.
Qed.
Lemma valid_lane l : 0<=l<8 ->
  Z.shiftr (cut (source st) 386 8) l mod 2^1=1 -> flag st 159120=true.
Proof.
  intros L E. assert (K:(Z.to_nat l<8)%nat) by lia.
  apply (live _ K (checks _ K)). rewrite Z2Nat.id by lia.
  rewrite <- (WalkPhase.nested _ 386 8 l 1) by lia.
  unfold cut at 1. rewrite bitSlice_alt by lia. unfold bitSlice'.
  change ((cut (source st) 386 8)/2^l mod 2^(l+1-l)=1).
  replace (l+1-l) with 1 by lia. now rewrite <- Z.shiftr_div_pow2 by lia.
Qed.
End Run.
End WalkGroup.
