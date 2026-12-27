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
From Huma Require Import HumaDutMatchPort HumaDutMatchFtq HumaDutStqPack.
Import StqPack MatchPort MatchFtq.
Module MatchFtqView.
Local Opaque array.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation E := (ev d st).
Lemma array_shift k q :
  0 <= q < 64 -> E (low k 6) = value 6 (63-q) ->
  E (RV.resize 447 (port k)) = value 447 (item st q).
Proof.
  intros Q L. pose proof (evaluate _ _ _ H registers) as A. rewrite total in A.
  unfold ev,RV.resize,RV.cast,port in *. cbn [evalExpr sfbits]. rewrite A,L.
  change (Sret (HMapBits (szBAnd
    (Build_SZ (Z.shiftr (pack st array mod 2^28608)
      ((((63-q) mod 2^6)*447) mod 2^32) mod 2^447) 447 false)
    (Build_SZ (2^447-1) 447 false))) = value 447 (item st q)).
  rewrite (Z.mod_small (63-q) (2^6) ltac:(lia)),(Z.mod_small ((63-q)*447) (2^32) ltac:(lia)).
  rewrite Pack.mask by (try lia;apply Z.mod_pos_bound;lia). reflexivity.
Qed.
End Run.
Lemma select_lane x l : 0<=l<8 ->
  Z.shiftr (bitSlice x 130 386) (l*32) mod 2^32 =
  bitSlice x (130 + 32*l) (130 + 32*l + 32).
Proof.
  intro L. rewrite !bitSlice_alt by lia. unfold bitSlice'.
  replace (130 + 32*l + 32 - (130 + 32*l)) with 32 by lia.
  rewrite <- !Z.shiftr_div_pow2 by lia.
  apply Z.bits_inj. intro j.
  destruct (Z_lt_ge_dec j 0); [now rewrite !Z.testbit_neg_r by lia|].
  destruct (Z_lt_ge_dec j 32); [|now rewrite !Z.mod_pow2_bits_high by lia].
  rewrite !Z.mod_pow2_bits_low, !Z.shiftr_spec, Z.mod_pow2_bits_low, Z.shiftr_spec by lia.
  f_equal. lia.
Qed.
Definition leaf st q l := word st (base q + l) mod 2^32.
Lemma line_value st q l : 0<=q<64 -> 0<=l<8 ->
  Z.shiftr (bitSlice (item st q) 130 386) (l*32) mod 2^32 = leaf st q l.
Proof.
  intros Q L. rewrite select_lane by lia.
  pose proof (proj1 (forallb_forall _ _) (fields _ Q) (Z.to_nat l)
    (proj2 (in_seq 8 0 (Z.to_nat l)) ltac:(lia))) as A.
  cbv beta in A. rewrite Z2Nat.id in A by lia.
  exact (field_value st _ _ _ _ 32 Q A ltac:(lia) ltac:(lia)).
Qed.
End MatchFtqView.
