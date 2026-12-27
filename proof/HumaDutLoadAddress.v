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
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require HumaStoreChecker.
Import LoadLogic LoadDecode.
Module LoadAddress.
Definition va st := word st 212615.
Definition mega st := parts (bitSlice (word st 104268) 20 30) (bitSlice (va st) 0 22) 10 22.
Definition page4k st := parts (bitSlice (word st 104328) 10 30) (bitSlice (va st) 0 12) 20 12.
Definition upper_leaf st := if flag st 83546 then mega st else 0.
Definition translated st :=
  if flag st 212934 then (if flag st 83578 then page4k st else upper_leaf st)
  else upper_leaf st.
Definition address st := if flag st 99402 then translated st else va st.

Section Join.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation G := (good d st).
Local Notation B := (PhysicalGuard.read d st).
Lemma combine w n a b x y :
  0 < w -> 0 < n < 2^32 -> G w a x -> G n b y ->
  G (w+n) (join (w+n) n a b) (parts x y w n).
Proof.
  intros W N [X A] [Y D]. split.
  - unfold parts. rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ Y).
    apply (HumaStoreChecker.bitwise_bounded Z.lor orb _ _ _ Z.lor_spec eq_refl); [lia| |].
    + rewrite Z.shiftl_mul_pow2,Z.pow_add_r by lia.
      pose proof (Z.pow_pos_nonneg 2 n ltac:(lia) ltac:(lia)). nia.
    + split;[lia|]. eapply Z.lt_le_trans;[exact (proj2 Y)|apply Z.pow_le_mono_r;lia].
  - exact (join_value _ _ _ _ _ _ _ _ W N A D).
Qed.
Definition stitch (t : tap) n :=
  join 32 n (tap_expr (32-n) t) (tap_expr n (Tap 212615 32 (Some 0) 827%nat 875%nat)).
Definition first := stitch (Tap 104268 32 (Some 20) 105%nat 101%nat) 22.
Definition second := stitch (Tap 104328 32 (Some 10) 105%nat 104%nat) 12.
Lemma huge : G 32 first (mega st).
Proof.
  apply (combine 10 22); [lia|lia| |].
  - exact (good_tap _ _ H 10 (Tap 104268 32 (Some 20) 105%nat 101%nat)
      ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)).
  - exact (good_tap _ _ H 22 (Tap 212615 32 (Some 0) 827%nat 875%nat)
      ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)).
Qed.
Lemma small : G 32 second (page4k st).
Proof.
  apply (combine 20 12); [lia|lia| |].
  - exact (good_tap _ _ H 20 (Tap 104328 32 (Some 10) 105%nat 104%nat)
      ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)).
  - exact (good_tap _ _ H 12 (Tap 212615 32 (Some 0) 827%nat 875%nat)
      ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)).
Qed.
Lemma mapped : G 32 (node 83630) (address st).
Proof.
  pose proof (tap_bit _ _ H 83546 269 637 ltac:(vm_compute;auto)) as A.
  pose proof (tap_bit _ _ H 83578 269 636 ltac:(vm_compute;auto)) as B1.
  pose proof (tap_bit _ _ H 212934 131 54 ltac:(vm_compute;auto)) as C.
  pose proof (tap_bit _ _ H 99402 828 456 ltac:(vm_compute;auto)) as D.
  assert (Z0 : G 32 (RV.lit 32 0) 0) by (split;[lia|reflexivity]).
  assert (V : G 32 (node 212615) (va st)).
  { exact (good_tap _ _ H 32 (Tap 212615 32 None 827%nat 875%nat)
      ltac:(lia) ltac:(vm_compute;auto)). }
  pose proof (mux _ _ H 83551 827 978 32 83546 first (RV.lit 32 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) A huge Z0) as U.
  pose proof (mux _ _ H 83587 828 41 32 83578 second (node 83551) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) B1 small U) as W.
  pose proof (mux _ _ H 83600 828 145 32 212934 (node 83587) (node 83551) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) C W U) as X.
  exact (mux _ _ H 83630 828 561 32 99402 (node 83600) (node 212615) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) D X V).
Qed.
Lemma output_address :
  PhysicalGuard.active st -> enabled st = true ->
  B 209290 (memory st) -> B 213086 (writing st) -> B 7237 (failed st) ->
  G 32 (node 100095) (address st).
Proof.
  intros [Act _] E M W F.
  pose proof (no_store _ E) as S.
  unfold enabled,accepted in E. rewrite !andb_true_iff,!negb_true_iff in E.
  destruct E as [[[I A] L] T].
  unfold failed,memory,writing,accepted in M,W,F. rewrite T,andb_false_r in F.
  rewrite S,andb_false_r in W. rewrite I,A,L,S in M.
  assert (R : B 104581 true) by
    exact (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) Act).
  pose proof (tap_bit _ _ H 208728 160 14 ltac:(vm_compute;auto)) as Y. rewrite I in Y.
  assert (Z0 : G 32 (RV.lit 32 0) 0) by (split;[lia|reflexivity]).
  assert (X : G 32 (node 212615) (va st)) by
    exact (good_tap _ _ H 32 (Tap 212615 32 None 827%nat 875%nat)
      ltac:(lia) ltac:(vm_compute;auto)).
  pose proof (mux _ _ H 83643 830 387 32 7237 (node 212615) (node 83630) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) F X mapped) as J.
  pose proof (mux _ _ H 83656 830 867 32 213086 (RV.lit 32 0) (node 83643) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) W Z0 J) as K.
  pose proof (mux _ _ H 83669 831 148 32 209290 (node 83656) (RV.lit 32 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) M K Z0) as U.
  pose proof (mux _ _ H 83682 831 424 32 104581 (node 83669) (RV.lit 32 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) R U Z0) as V.
  exact (mux _ _ H 100095 832 204 32 208728 (RV.lit 32 0) (node 83682) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) Y Z0 V).
Qed.
End Join.
End LoadAddress.
