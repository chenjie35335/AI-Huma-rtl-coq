From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadBank.
Module PipelineLoadWordBank.
Import Bus Pack ReadBank.
(* LDQ raw response wires, ordered by the logical queue slot. *)
Definition group0 := Bank
  [Tap 325551 32 None 836 150; Tap 320052 32 None 836 144; Tap 314382 32 None 836 138; Tap 308643 32 None 836 132; Tap 303146 32 None 836 126; Tap 297741 32 None 836 120; Tap 292408 32 None 836 114; Tap 286989 32 None 836 108]
  [Tap 281963 32 None 836 102; Tap 279307 32 None 836 96; Tap 274064 32 None 836 84; Tap 359706 32 None 836 78; Tap 355389 32 None 836 72; Tap 350964 32 None 836 66; Tap 346544 32 None 836 60; Tap 342135 32 None 836 54]
  [Tap 301626 32 None 836 48; Tap 345323 32 None 836 42; Tap 335025 32 None 836 36; Tap 334569 32 None 836 30; Tap 333655 32 None 836 18; Tap 333544 32 None 836 12; Tap 333501 32 None 836 6; Tap 333459 32 None 836 0]
  [Tap 332990 32 None 835 906; Tap 332948 32 None 835 900; Tap 332908 32 None 835 894; Tap 332866 32 None 835 888; Tap 332824 32 None 835 882; Tap 332659 32 None 835 876; Tap 332425 32 None 835 864; Tap 332289 32 None 835 858].
Lemma checked0 : ready group0.
Proof. unfold ready,block. repeat match goal with |- _ /\ _ => split | |- Forall _ _ => apply taps_all end;
  vm_compute;repeat constructor;discriminate. Qed.
Definition group1 := Bank
  [Tap 332146 32 None 835 852; Tap 332102 32 None 835 846; Tap 332053 32 None 835 840; Tap 332005 32 None 835 834; Tap 331907 32 None 835 828; Tap 331859 32 None 835 822; Tap 331806 32 None 835 816; Tap 331764 32 None 835 810]
  [Tap 331715 32 None 835 798; Tap 331669 32 None 835 792; Tap 331626 32 None 835 786; Tap 331580 32 None 835 768; Tap 331535 32 None 835 756; Tap 331494 32 None 835 750; Tap 331449 32 None 835 744; Tap 331218 32 None 835 738]
  [Tap 331046 32 None 835 732; Tap 330997 32 None 835 726; Tap 330951 32 None 835 714; Tap 330873 32 None 835 708; Tap 330826 32 None 835 702; Tap 330748 32 None 835 696; Tap 330704 32 None 835 690; Tap 330631 32 None 836 156]
  [Tap 330533 32 None 836 90; Tap 330423 32 None 836 24; Tap 330381 32 None 835 870; Tap 330328 32 None 835 804; Tap 330144 32 None 835 720; Tap 330102 32 None 835 762; Tap 329671 32 None 835 780; Tap 329627 32 None 835 774].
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
End PipelineLoadWordBank.
