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

(* Both source ports read the same bank in a given retirement slot.  The
   lowering packs x0 at the top and uses the complemented index as shift. *)
Module ReadBank.
Import Pack Select Bus.
Record bank := Bank { q0 : list tap; q1 : list tap; q2 : list tap; q3 : list tap }.
Definition quarter q := tree_of 32 (map (tap_expr 32) q).
Definition full b := join 1024 512
  (join 512 256 (quarter (q0 b)) (quarter (q1 b)))
  (join 512 256 (quarter (q2 b)) (quarter (q3 b))).
Definition val st q := map (pick st 32) q.
Definition words st b :=
  ((val st (q0 b) ++ val st (q1 b)) ++ (val st (q2 b) ++ val st (q3 b)))%list.
Definition block q := List.length q = 8%nat /\ Forall (proper 32) q.
Definition ready b := block (q0 b) /\ block (q1 b) /\ block (q2 b) /\ block (q3 b).
Definition index_expr inst off :=
  VExprUniOp VUniNeg (RV.resize 6
     (join 6 5 (RV.lit 1 0) (VExprPriSelectConstRange (node inst) (RV.num (off+5-1)) (RV.num off)))).
Definition legal_index id :=
  VExprBinOp VBinGe (sign (node id)) (sign (RV.lit 6 32)).
Definition upper_bit id := VExprPriSelectConstRange (node id) (RV.num 5) (RV.num 5).
Definition shift_expr b id :=
  VExprBinOp VBinShr (full b) (VExprBinOp VBinMul (low id 5) (RV.num 32)).
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Lemma packed_quarter q : block q -> packed d st 32 256 (quarter q) (val st q).
Proof.
  intros [L T].
  destruct (available_taps d st H 32 q ltac:(lia) T) as [A B].
  unfold val. rewrite <- B. apply tree_values; [lia|now rewrite length_map|now apply all_values].
Qed.
Lemma packed_full b : ready b -> packed d st 32 1024 (full b) (words st b).
Proof.
  intros (A&B&C&D).
  pose proof (branch d st 32 256 _ _ _ _ ltac:(lia) (packed_quarter _ A) (packed_quarter _ B)) as L.
  pose proof (branch d st 32 256 _ _ _ _ ltac:(lia) (packed_quarter _ C) (packed_quarter _ D)) as R.
  exact (branch d st 32 512 _ _ _ _ ltac:(lia) L R).
Qed.

Lemma shift_bank b id a v :
  ready b -> 0 <= a < 32 -> ev d st (low id 5) = value 5 (31-a) ->
  nth_error (words st b) (Z.to_nat a) = Some v ->
  ev d st (RV.resize 32 (shift_expr b id)) = value 32 v.
Proof.
  intros Ready A Addr N.
  destruct (packed_full b Ready) as [_ [_ [z [P G]]]].
  destruct (G _ _ N) as [V T].
  unfold ev,RV.resize,RV.cast,shift_expr. cbn [evalExpr sfbits].
  unfold ev in P,Addr. rewrite P,Addr.
  change (Sret (HMapBits (szBAnd
     (Build_SZ ((Z.shiftr (z mod 2^1024) ((((31-a) mod 2^5) * 32) mod 2^32)) mod 2^32) 32 false)
     (Build_SZ (2^32-1) 32 false))) = value 32 v).
  rewrite (Z.mod_small (31-a) (2^5) ltac:(lia)), (Z.mod_small ((31-a)*32) (2^32) ltac:(lia)).
  rewrite mask by (try lia;apply Z.mod_pos_bound;lia).
  unfold value,bits. repeat f_equal. apply Z.bits_inj. intro j.
  destruct (Z_lt_ge_dec j 32) as [L|L].
  - rewrite Z.mod_pow2_bits_low by lia.
    destruct (Z_lt_ge_dec j 0) as [J|J].
    + now rewrite !Z.testbit_neg_r by lia.
    + rewrite Z.shiftr_spec, Z.mod_pow2_bits_low by lia.
      rewrite <- (T j ltac:(lia)), Z2Nat.id by lia. f_equal. lia.
  - rewrite Z.mod_pow2_bits_high by lia. rewrite <- (Z.mod_small _ _ V) at 1.
    now rewrite Z.mod_pow2_bits_high by lia.
Qed.
End Run.
End ReadBank.
