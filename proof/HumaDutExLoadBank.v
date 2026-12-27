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

From Huma Require Import HumaDutReadBank.
Module ExLoadBank.
Import Bus Pack Select ReadBank.
(* LDQ result wires, ordered by the logical queue slot. *)
Definition group0 := Bank
  [Tap 358761 32 None 577 129; Tap 358313 32 None 577 122; Tap 357878 32 None 577 115; Tap 357464 32 None 577 108; Tap 357037 32 None 577 101; Tap 356616 32 None 577 94; Tap 356165 32 None 577 87; Tap 355711 32 None 577 80]
  [Tap 355260 32 None 577 73; Tap 354810 32 None 577 66; Tap 354360 32 None 577 52; Tap 353947 32 None 577 45; Tap 353504 32 None 577 38; Tap 353099 32 None 577 31; Tap 352673 32 None 577 24; Tap 352250 32 None 577 17]
  [Tap 351796 32 None 577 10; Tap 351352 32 None 577 3; Tap 350901 32 None 576 1069; Tap 350442 32 None 576 1062; Tap 349998 32 None 576 1048; Tap 349553 32 None 576 1041; Tap 349111 32 None 576 1034; Tap 348706 32 None 576 1027]
  [Tap 348301 32 None 576 1020; Tap 347888 32 None 576 1013; Tap 347439 32 None 576 1006; Tap 346985 32 None 576 999; Tap 346542 32 None 576 992; Tap 346082 32 None 576 985; Tap 345629 32 None 576 971; Tap 345183 32 None 576 964].
Lemma checked0 : ready group0.
Proof. unfold ready,block. repeat match goal with |- _ /\ _ => split | |- Forall _ _ => apply taps_all end;
  vm_compute;repeat constructor;discriminate. Qed.
Definition group1 := Bank
  [Tap 344740 32 None 576 957; Tap 344330 32 None 576 950; Tap 343904 32 None 576 943; Tap 343498 32 None 576 936; Tap 343047 32 None 576 929; Tap 342628 32 None 576 922; Tap 342192 32 None 576 915; Tap 341733 32 None 576 908]
  [Tap 341291 32 None 576 894; Tap 339414 32 None 576 887; Tap 334351 32 None 576 880; Tap 329603 32 None 576 852; Tap 324020 32 None 576 845; Tap 318471 32 None 576 838; Tap 312741 32 None 576 831; Tap 307061 32 None 576 824]
  [Tap 301672 32 None 576 817; Tap 296267 32 None 576 810; Tap 290946 32 None 576 796; Tap 285463 32 None 576 789; Tap 281051 32 None 576 782; Tap 278055 32 None 576 775; Tap 272707 32 None 576 768; Tap 358626 32 None 577 140]
  [Tap 354218 32 None 577 59; Tap 349790 32 None 576 1055; Tap 345371 32 None 576 978; Tap 340298 32 None 576 901; Tap 287403 32 None 576 803; Tap 348535 32 None 576 859; Tap 334860 32 None 576 873; Tap 333953 32 None 576 866].
Lemma checked1 : ready group1.
Proof. unfold ready,block. repeat match goal with |- _ /\ _ => split | |- Forall _ _ => apply taps_all end;
  vm_compute;repeat constructor;discriminate. Qed.
Definition vector := join 2048 1024 (full group0) (full group1).
Definition contents st := (words st group0 ++ words st group1)%list.
Definition read st a := nth (Z.to_nat a) (contents st) 0.
Definition shift k :=
  VExprBinOp VBinShr vector (VExprBinOp VBinMul (low k 6) (RV.num 32)).
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Lemma packed_vector : packed d st 32 2048 vector (contents st).
Proof.
  exact (branch d st 32 1024 _ _ _ _ ltac:(lia)
    (packed_full d st H _ checked0) (packed_full d st H _ checked1)).
Qed.
Lemma access k a :
  0 <= a < 64 -> ev d st (low k 6) = value 6 (63-a) ->
  0 <= read st a < 2^32 /\
  ev d st (RV.resize 32 (shift k)) = value 32 (read st a).
Proof.
  intros A Addr.
  destruct packed_vector as [_ [L [z [P G]]]].
  assert (N : nth_error (contents st) (Z.to_nat a) = Some (read st a)).
  { apply nth_error_nth'. lia. }
  destruct (G _ _ N) as [V T]. split;[exact V|].
  unfold ev,RV.resize,RV.cast,shift. cbn [evalExpr sfbits].
  unfold ev in P,Addr. rewrite P,Addr.
  change (Sret (HMapBits (szBAnd
     (Build_SZ ((Z.shiftr (z mod 2^2048) ((((63-a) mod 2^6) * 32) mod 2^32)) mod 2^32) 32 false)
     (Build_SZ (2^32-1) 32 false))) = value 32 (read st a)).
  rewrite (Z.mod_small (63-a) (2^6) ltac:(lia)), (Z.mod_small ((63-a)*32) (2^32) ltac:(lia)).
  rewrite mask by (try lia;apply Z.mod_pos_bound;lia).
  unfold value,bits. repeat f_equal. apply Z.bits_inj. intro j.
  destruct (Z_lt_ge_dec j 32) as [J|J].
  - rewrite Z.mod_pow2_bits_low by lia.
    destruct (Z_lt_ge_dec j 0) as [I|I].
    + now rewrite !Z.testbit_neg_r by lia.
    + rewrite Z.shiftr_spec, Z.mod_pow2_bits_low by lia.
      rewrite <- (T j ltac:(lia)), Z2Nat.id by lia. f_equal. lia.
  - rewrite Z.mod_pow2_bits_high by lia. rewrite <- (Z.mod_small _ _ V) at 1.
    now rewrite Z.mod_pow2_bits_high by lia.
Qed.
End Run.
End ExLoadBank.
