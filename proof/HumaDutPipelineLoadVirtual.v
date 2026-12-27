From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutSelect.
Import Frame Select.
From Huma Require Import HumaDutBus.
Import Bus.

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.
From Huma Require Import HumaDutLoadDecode HumaDutLoadAddress HumaDutUValue HumaDutNpcNextStep HumaDutSeqCompare HumaDutPc.
Module PipelineLoadVirtual.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Local Notation G := (good d st).
Lemma route : PhysicalGuard.active st -> LoadDecode.enabled st=true -> LoadAddress.va st=word st 212477.
Proof.
  intros [A _] E. unfold LoadDecode.enabled, LoadDecode.accepted in E.
  rewrite !andb_true_iff in E. destruct E as [[[D R] L] _]. apply negb_true_iff in D.
  assert (X104581 : B 104581 true) by
    exact (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) A).
  pose proof (tap_bit _ _ H 208728 160%nat 14%nat ltac:(vm_compute;auto)) as X208728.
  pose proof (tap_bit _ _ H 209125 191%nat 81%nat ltac:(vm_compute;auto)) as X209125.
  rewrite D in X208728. rewrite R in X209125.
  pose proof (PhysicalPc.get _ _ H 212477 32 826 343 ltac:(vm_compute;auto)) as V.
  assert (Z0:G 32 (RV.lit 32 0) 0) by (split;[lia|reflexivity]).
  pose proof (decode_eq _ _ H 209169 198%nat 102%nat 8227 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209169.
  pose proof (decode_eq _ _ H 209176 198%nat 103%nat 4131 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209176.
  pose proof (decode_eq _ _ H 209190 198%nat 104%nat 35 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209190.
  pose proof (decode_eq _ _ H 209193 198%nat 105%nat 20483 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209193.
  pose proof (decode_eq _ _ H 209204 198%nat 106%nat 16387 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209204.
  pose proof (decode_eq _ _ H 209215 198%nat 107%nat 8195 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209215.
  pose proof (decode_eq _ _ H 209216 198%nat 108%nat 4099 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209216.
  pose proof (decode_eq _ _ H 209231 198%nat 109%nat 3 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209231.
  pose proof (LoadLogic.mux _ _ H 212488 826 490 32 209231 (node 212477) (RV.lit 32 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X209231 V Z0) as M212488.
  pose proof (LoadLogic.mux _ _ H 212501 826 621 32 209216 (node 212477) (node 212488) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X209216 V M212488) as M212501.
  pose proof (LoadLogic.mux _ _ H 212514 826 739 32 209215 (node 212477) (node 212501) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X209215 V M212501) as M212514.
  pose proof (LoadLogic.mux _ _ H 212525 827 3 32 209204 (node 212477) (node 212514) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X209204 V M212514) as M212525.
  pose proof (LoadLogic.mux _ _ H 212540 827 147 32 209193 (node 212477) (node 212525) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X209193 V M212525) as M212540.
  pose proof (LoadLogic.mux _ _ H 212551 827 289 32 209190 (node 212477) (node 212540) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X209190 V M212540) as M212551.
  pose proof (LoadLogic.mux _ _ H 212563 827 428 32 209176 (node 212477) (node 212551) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X209176 V M212551) as M212563.
  pose proof (LoadLogic.mux _ _ H 212577 827 565 32 209169 (node 212477) (node 212563) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X209169 V M212563) as M212577.
  pose proof (LoadLogic.mux _ _ H 212588 827 669 32 209125 (node 212577) (RV.lit 32 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X209125 M212577 Z0) as M212588.
  pose proof (LoadLogic.mux _ _ H 212601 827 772 32 104581 (node 212588) (RV.lit 32 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X104581 M212588 Z0) as M212601.
  pose proof (LoadLogic.mux _ _ H 212615 827 875 32 208728 (RV.lit 32 0) (node 212601) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X208728 Z0 M212601) as M212615.
  unfold LoadAddress.va. rewrite (UValue.pin_value _ _ H 212615 827 875 _ ltac:(vm_compute;auto) (proj2 M212615)).
  unfold LoadDecode.load in L. unfold hit in L |- *.
  generalize L. generalize (decode st mod 2^32). intros q Y.
  rewrite !orb_true_iff,!Z.eqb_eq in Y. destruct Y as [<-|[<-|[<-|[<-| <-]]]];reflexivity.
Qed.
Lemma sum : PhysicalGuard.active st -> LoadDecode.enabled st=true ->
 LoadAddress.va st=(SeqCompare.a st+word st 21386) mod 2^32.
Proof. intros A E. rewrite (route A E). exact (NpcNextStep.add_reg _ _ H). Qed.
End Circuit.
End PipelineLoadVirtual.
