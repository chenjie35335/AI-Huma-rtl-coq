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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode HumaDutLoadAddress
  HumaDutStoreDecode HumaDutStoreTrace HumaStore.
Import LoadLogic LoadDecode LoadAddress.
Module StoreDecodeData.
Definition rs2 st := word st 215215.
Definition operand n :=
  if n =? 32 then node 215215
  else tap_expr n (Tap 215215 32 (Some 0) 826%nat 229%nat).
Definition expand n := join 64 n (RV.lit (64-n) 0) (operand n).
Definition candidate st := Z.land (rs2 st) (spec_mask (StoreDecode.size st)).
Section Paths.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation G := (good d st).
Local Notation B := (PhysicalGuard.read d st).
Lemma expanded n : sizes n -> G 64 (expand n) (rs2 st mod 2^n).
Proof.
  intro N. assert (W : 0 < n <= 32) by (unfold sizes in N;lia).
  assert (R : G n (operand n) (rs2 st mod 2^n)).
  { unfold operand. destruct (Z.eqb_spec n 32) as [->|D].
    - assert (T : G 32 (node 215215) (rs2 st)) by
        exact (good_tap _ _ H 32 (Tap 215215 32 None 826%nat 229%nat)
          ltac:(lia) ltac:(vm_compute;auto)).
      now rewrite (Z.mod_small _ _ (proj1 T)).
    - pose proof (good_tap _ _ H n (Tap 215215 32 (Some 0) 826%nat 229%nat)
        ltac:(lia) ltac:(split;[vm_compute;auto|cbn;lia])) as T.
      cbn [pick offset key] in T. rewrite Z.add_0_l,bitSlice_alt in T by lia.
      unfold bitSlice' in T. rewrite Z.sub_0_r,Z.pow_0_r,Z.div_1_r in T. exact T. }
  assert (Z0 : G (64-n) (RV.lit (64-n) 0) 0).
  { split; [split; [lia|apply Z.pow_pos_nonneg;lia]|reflexivity]. }
  pose proof (combine _ _ (64-n) n _ _ _ _ ltac:(lia) ltac:(lia) Z0 R) as V.
  unfold parts in V. rewrite Zmod_0_l,Z.shiftl_0_l,Z.lor_0_l,Z.mod_mod in V
    by (try apply Z.pow_nonzero;lia).
  replace (64-n+n) with 64 in V by lia. exact V.
Qed.
Lemma physical :
  PhysicalGuard.active st -> StoreDecode.enabled st = true ->
  G 64 (node 100014) (rs2 st mod 2^(StoreDecode.size st)).
Proof.
  intros [A _] E. unfold StoreDecode.enabled,writing,accepted in E.
  rewrite !andb_true_iff,!negb_true_iff in E. destruct E as [[[I U] T] _].
  assert (S : B 104581 true) by
    exact (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) A).
  pose proof (tap_bit _ _ H 208728 160 14 ltac:(vm_compute;auto)) as IRQ. rewrite I in IRQ.
  pose proof (tap_bit _ _ H 209125 191 81 ltac:(vm_compute;auto)) as OK. rewrite U in OK.
  pose proof (decode_eq _ _ H 209169 198 102 8227 ltac:(vm_compute;reflexivity) ltac:(lia)) as SW.
  pose proof (decode_eq _ _ H 209176 198 103 4131 ltac:(vm_compute;reflexivity) ltac:(lia)) as SH.
  pose proof (decode_eq _ _ H 209190 198 104 35 ltac:(vm_compute;reflexivity) ltac:(lia)) as SB.
  assert (Z0 : G 64 (RV.lit 64 0) 0) by (split; [lia|reflexivity]).
  pose proof (mux _ _ H 19431 826 344 64 209190 (expand 8) (RV.lit 64 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) SB (expanded 8 ltac:(unfold sizes;auto)) Z0) as X.
  pose proof (mux _ _ H 19488 826 493 64 209176 (expand 16) (node 19431) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) SH (expanded 16 ltac:(unfold sizes;auto)) X) as Y.
  pose proof (mux _ _ H 19550 826 623 64 209169 (expand 32) (node 19488) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) SW (expanded 32 ltac:(unfold sizes;auto)) Y) as Z1.
  assert (D : G 64 (node 19550) (rs2 st mod 2^(StoreDecode.size st))).
  { revert T Z1. unfold store,StoreDecode.size.
    destruct (hit st 8227), (hit st 4131), (hit st 35); auto;discriminate. }
  pose proof (mux _ _ H 99284 826 741 64 209125 (node 19550) (RV.lit 64 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) OK D Z0) as V.
  pose proof (mux _ _ H 99871 827 42 64 104581 (node 99284) (RV.lit 64 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S V Z0) as P.
  exact (mux _ _ H 100014 827 186 64 208728 (RV.lit 64 0) (node 99871) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) IRQ Z0 P).
Qed.
End Paths.
Theorem trace start env snapshots k :
  DutTrace.legal start env snapshots k ->
  let st := fst (snapshots k) in
  PhysicalGuard.active st -> StoreDecode.enabled st = true ->
  StoreTrace.low_signal st 100014 64 32 (candidate st).
Proof.
  intros L st A E. destruct (at_edge _ _ _ _ L) as [d H].
  exists (rs2 st mod 2^(StoreDecode.size st)).
  split; [exact (StoreDecode.signal _ _ _ _ _ (physical _ _ H A E))|].
  unfold candidate. assert (M : spec_mask (StoreDecode.size st) = Z.ones (StoreDecode.size st)).
  { unfold StoreDecode.size. destruct (hit st 8227), (hit st 4131);reflexivity. }
  rewrite M,Z.land_ones by (pose proof (StoreDecode.width_range st);lia).
  apply Z.mod_small. pose proof (StoreDecode.width_range st) as W.
  pose proof (Z.mod_pos_bound (rs2 st) _ (Z.pow_pos_nonneg 2 (StoreDecode.size st)
    ltac:(lia) ltac:(lia))) as B.
  split; [lia|]. eapply Z.lt_le_trans;[exact (proj2 B)|].
  apply Z.pow_le_mono_r. all: unfold StoreDecode.size;destruct (hit st 8227),(hit st 4131);lia.
Qed.
End StoreDecodeData.
Print Assumptions StoreDecodeData.trace.
