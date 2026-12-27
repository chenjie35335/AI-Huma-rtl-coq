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
From Huma Require Import HumaDutFtqPcBank HumaDutFtqPcIndex.
Import FtqPcBank FtqPcIndex.
From Huma Require Import HumaDutFtqPcPorts.
Module FtqPcRead.
Import FtqPcPorts.
Definition row z a := Z.shiftr (z mod 2^16384) ((63-a)*256) mod 2^256.
Definition cell z a b := Z.shiftr (row z a) ((7-b)*32) mod 2^32.
Definition pc st := nth (Z.to_nat (addr st 6*8 + addr st 3)) (contents st) 0.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma read_row p a z bank :
  0<=a<64 -> ev d st bank = value 16384 z ->
  ev d st (low (id (index p)) 6) = value 6 (63-a) ->
  ev d st (RV.resize 256 (shift 6 256 bank p)) = value 256 (row z a).
Proof.
  intros A V Q. unfold ev,RV.resize,RV.cast,shift in *. cbn [evalExpr sfbits]. rewrite V,Q.
  change (Sret (HMapBits (szBAnd
     (Build_SZ ((Z.shiftr (z mod 2^16384) ((((63-a) mod 2^6) * 256) mod 2^32)) mod 2^256) 256 false)
     (Build_SZ (2^256-1) 256 false))) = value 256 (row z a)).
  rewrite (Z.mod_small (63-a) (2^6) ltac:(lia)), (Z.mod_small ((63-a)*256) (2^32) ltac:(lia)).
  rewrite mask by (try lia;apply Z.mod_pos_bound;lia). reflexivity.
Qed.
Lemma port_value p q z :
  routed d st -> ev d st vector = value 16384 z ->
  wired 6 256 vector p -> wired 3 32 (op (result p)) q ->
  good d st 32 (op (result q)) (cell z (addr st 6) (addr st 3)).
Proof.
  intros U V P Q.
  pose proof (address d st H 6 (or_intror eq_refl)) as A.
  pose proof (address d st H 3 (or_introl eq_refl)) as B.
  assert (W:0<=row z (addr st 6)<2^256) by (apply Z.mod_pos_bound;lia).
  pose proof (access d st H 6 256 vector p (row z (addr st 6)) (or_intror eq_refl) ltac:(lia) P U W (read_row p _ _ _ A V)) as R.
  apply (access _ _ H 3 32 _ q _ (or_introl eq_refl) ltac:(lia) Q U).
  - apply Z.mod_pos_bound;lia.
  - intro I. apply (FetchLine.shift d st (op (result p)) (low (id (index q)) 3) (row z (addr st 6)) (7-addr st 3) R). split;[change (0<=addr st 3<8) in B;change (0<=7-addr st 3<8);lia|exact I].
Qed.
Lemma unpack z a b v : 0<=a<64 -> 0<=b<8 -> 0<=v<2^32 ->
  (forall j, 0<=j<32 -> Z.testbit z (j+16384-(Z.of_nat (Z.to_nat (a*8+b))+1)*32) = Z.testbit v j) ->
  cell z a b = v.
Proof.
  intros A B V T. apply Z.bits_inj. intro j. unfold cell,row.
  destruct (Z_lt_ge_dec j 32) as [J|J].
  - destruct (Z_lt_ge_dec j 0) as [I|I].
    + now rewrite !Z.testbit_neg_r by lia.
    + rewrite Z.mod_pow2_bits_low,Z.shiftr_spec,Z.mod_pow2_bits_low,
        Z.shiftr_spec,Z.mod_pow2_bits_low by lia.
      rewrite <- (T j ltac:(lia)),Z2Nat.id by lia. f_equal. lia.
  - rewrite Z.mod_pow2_bits_high by lia. rewrite <- (Z.mod_small _ _ V) at 1.
    now rewrite Z.mod_pow2_bits_high by lia.
Qed.
Theorem read : routed d st -> word st 130106 = pc st /\ word st 130260 = pc st.
Proof.
  intro U. destruct (packed_vector d st H) as [_ [L [z [V T]]]].
  pose proof (address d st H 6 (or_intror eq_refl)) as A.
  pose proof (address d st H 3 (or_introl eq_refl)) as B.
  change (0<=addr st 6<64) in A. change (0<=addr st 3<8) in B.
  assert (N : nth_error (contents st) (Z.to_nat (addr st 6*8+addr st 3)) = Some (pc st)).
  { apply nth_error_nth'. lia. }
  destruct (T _ _ N) as [Y X].
  pose proof (unpack _ _ _ _ A B Y X) as W.
  pose proof (proj2 (port_value _ _ _ U V (proj1 trap) (proj2 trap))) as M.
  pose proof (proj2 (port_value _ _ _ U V (proj1 slot) (proj2 slot))) as S.
  rewrite W in M,S.
  change (rd d st 130106 = value 32 (pc st)) in M.
  change (rd d st 130260 = value 32 (pc st)) in S.
  rewrite (proj1 (typed _ _ H 267 631 130106 32 ltac:(vm_compute;auto))) in M.
  rewrite (proj1 (typed _ _ H 267 632 130260 32 ltac:(vm_compute;auto))) in S.
  unfold word. rewrite M,S. split;reflexivity.
Qed.
End Circuit.
End FtqPcRead.
