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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutExMul HumaDutExMulMask HumaDutExMulWinner HumaDutStatusBits.
Module ExMulResult.
Import ExMulMask ExMulWinner StatusBits.
Lemma field_ext x o w y : 0<=o -> 0<w -> 0<=y<2^w ->
  (forall i, 0<=i<w -> Z.testbit x (i+o) = Z.testbit y i) -> field x o w = y.
Proof.
  intros O W Y T. apply Z.bits_inj'. intros i I. destruct (Z.lt_ge_cases i w).
  - rewrite field_bit by lia. apply T. lia.
  - unfold field. rewrite bitSlice_alt by lia. unfold bitSlice'.
    rewrite <- (Z.mod_small _ _ Y),!Z.mod_pow2_bits_high by lia. reflexivity.
Qed.
Lemma range_field x o w : 0<=o -> 0<w -> 0<=field x o w<2^w.
Proof.
  intros O W. unfold field. rewrite bitSlice_alt by lia. unfold bitSlice'.
  replace (o+w-o) with w by lia. apply Z.mod_pos_bound. apply Z.pow_pos_nonneg;lia.
Qed.
Ltac step_bit :=
  rewrite part_bit by lia;
  match goal with |- context [ ?a <? ?b ] => destruct (a <? b) eqn:D; [apply Z.ltb_lt in D|apply Z.ltb_ge in D]; try lia; clear D end.
Definition packet193 v x :=
  parts (parts v (parts (field x 47 32) 0 32 7) 1 39)
    (parts (parts (field x 0 40) 14 40 5) (parts (field x 40 7) 0 7 101) 45 108) 40 153.
Definition packet79 x y a b c := parts x (parts (parts a y 7 7) (parts b c 1 32) 14 33) 32 47.
Lemma projection v x :
  field (packet193 v x) 160 32 = field x 47 32 /\
  field (packet193 v x) 146 7 = field x 33 7 /\
  field (packet193 v x) 145 1 = field x 32 1 /\
  field (packet193 v x) 113 32 = field x 0 32.
Proof.
  unfold packet193. repeat split; apply field_ext; try lia; try (apply range_field;lia);
    intros i I; repeat step_bit; rewrite !field_bit by lia; f_equal;lia.
Qed.
Lemma entry x y a b c : 0<=x<2^32 -> 0<=y<2^7 ->
  field (packet79 x y a b c) 47 32 = x /\ field (packet79 x y a b c) 33 7 = y.
Proof.
  intros X Y. unfold packet79. split; apply field_ext;try lia;
    intros i I;repeat step_bit; f_equal;lia.
Qed.
Definition routed st w k x y := word st k = x /\ field (word st w) 146 7 = y.
Definition lane0 : ArbIssue.lane := (Channel 0 (L 255972 862 1240) (L 255991 862 1259),
  ArbKill.Request (L 53434 382 260) (Tap 53201 193 (Some 145) 380 774) (Tap 53201 193 (Some 113) 380 774)
    (L 34880 383 1026) (L 34881 385 177) (L 34882 382 258) (L 34883 383 1025) (L 34884 385 176) (L 34885 387 501) (L 34886 390 40)).
Lemma lane0_position : nth_error ArbIssue.lanes 9 = Some lane0. Proof. reflexivity. Qed.
Definition lane2 : ArbIssue.lane := (Channel 2 (L 255982 862 1250) (L 256001 862 1269),
  ArbKill.Request (L 53441 381 35) (Tap 53218 193 (Some 145) 379 186) (Tap 53218 193 (Some 113) 379 186)
    (L 34896 383 463) (L 34897 384 188) (L 34898 381 33) (L 34899 383 462) (L 34900 384 187) (L 34901 386 173) (L 34902 388 229)).
Lemma lane2_position : nth_error ArbIssue.lanes 7 = Some lane2. Proof. reflexivity. Qed.
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Lemma route0 : flag st 56672 = true ->
  routed st 53201 53437 (field (word st 56669) 47 32) (field (word st 56669) 33 7).
Proof.
  intro M. pose proof (winner53201 _ _ H M) as W.
  change (word st 53201 = packet193 (word st 56672) (word st 56669)) in W.
  pose proof (projection (word st 56672) (word st 56669)) as [X [Y _]].
  pose proof (ArbExec.path d st
    lane0
    (ArbExec.Route (ArbExec.packed 53201 380 774 146) (L 53437 382 261)
      (L 53436 355 257) ArbExec.bypass (ArbExec.packed 53201 380 774 160))
    H ltac:(vm_compute;repeat constructor;discriminate)) as P.
  change (word st 53437 = if flag st 53436 then word st 57202 else field (word st 53201) 160 32) in P.
  unfold routed. rewrite P,(ExMul.no_csr _ _ H M),W. exact (conj X Y).
Qed.
Lemma route2 : flag st 56756 = true ->
  routed st 53218 53444 (field (word st 56752) 47 32) (field (word st 56752) 33 7).
Proof.
  intro M. pose proof (winner53218 _ _ H M) as W.
  change (word st 53218 = packet193 (word st 56756) (word st 56752)) in W.
  pose proof (projection (word st 56756) (word st 56752)) as [X [Y _]].
  pose proof (ArbExec.path d st
    lane2
    (ArbExec.Route (ArbExec.packed 53218 379 186 146) (L 53444 381 36)
      (L 53443 301 176) ArbExec.bypass (ArbExec.packed 53218 379 186 160))
    H ltac:(vm_compute;repeat constructor;discriminate)) as P.
  change (word st 53444 = if flag st 53443 then word st 57202 else field (word st 53218) 160 32) in P.
  unfold routed. rewrite P,(ArbInteger.exact_select _ _ H 53443),W. exact (conj X Y).
Qed.
End Run.
End ExMulResult.
