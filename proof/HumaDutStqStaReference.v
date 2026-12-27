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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
Import StqUpdate StqWrite StqTrace.
From Huma Require Import HumaDutLoadDecode HumaDutLoadAddress HumaDutLoadHistory
  HumaDutSeqCompare HumaDutNpcNextStep HumaDutStqProtocol.
Module StqStaReference.
Import LoadLogic.
Definition sum st := (SeqCompare.a st + word st 21386) mod 2^32.
Lemma effective d st :
  observed d st -> PhysicalGuard.active st ->
  LoadDecode.accepted st = true -> LoadDecode.store st = true ->
  LoadAddress.va st = sum st.
Proof.
  intros H [A _] E S.
  assert (X104581 : PhysicalGuard.read d st 104581 true) by
    exact (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) A).
  pose proof (tap_bit _ _ H 208728 160%nat 14%nat ltac:(vm_compute;auto)) as X208728.
  pose proof (tap_bit _ _ H 209125 191%nat 81%nat ltac:(vm_compute;auto)) as X209125.
  pose proof (decode_eq _ _ H 209169 198%nat 102%nat 8227 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209169.
  pose proof (decode_eq _ _ H 209176 198%nat 103%nat 4131 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209176.
  pose proof (decode_eq _ _ H 209190 198%nat 104%nat 35 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209190.
  pose proof (full _ _ H (Pin 212477 826 343) 32 ltac:(lia) ltac:(vm_compute;auto)) as X.
  pose proof (full _ _ H (Pin 212540 827 147) 32 ltac:(lia) ltac:(vm_compute;auto)) as O.
  assert (Z:good d st 32 (RV.lit 32 0) 0) by (split;[lia|reflexivity]).
  pose proof (mux _ _ H 212551 827 289 32 209190 (node 212477) (node 212540) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X209190 X O) as W212551.
  pose proof (mux _ _ H 212563 827 428 32 209176 (node 212477) (node 212551) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X209176 X W212551) as W212563.
  pose proof (mux _ _ H 212577 827 565 32 209169 (node 212477) (node 212563) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X209169 X W212563) as W212577.
  pose proof (mux _ _ H 212588 827 669 32 209125 (node 212577) (RV.lit 32 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X209125 W212577 Z) as W212588.
  pose proof (mux _ _ H 212601 827 772 32 104581 (node 212588) (RV.lit 32 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X104581 W212588 Z) as W212601.
  pose proof (mux _ _ H 212615 827 875 32 208728 (RV.lit 32 0) (node 212601) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X208728 Z W212601) as W212615.
  destruct W212615 as [_ W]. unfold ev in W. cbn [evalExpr node] in W. fold (rd d st 212615) in W.
  rewrite (proj1 (typed _ _ H 827 875 212615 32 ltac:(vm_compute;auto))) in W.
  unfold LoadDecode.accepted in E. rewrite andb_true_iff,negb_true_iff in E. destruct E as [P Q].
  rewrite P,Q in W. unfold LoadDecode.store in S. unfold LoadAddress.va,sum.
  rewrite <- (NpcNextStep.add_reg _ _ H). unfold word at 1. rewrite W.
  destruct (hit st 8227),(hit st 4131),(hit st 35);try discriminate;reflexivity.
Qed.
Lemma key_funct x : Z.shiftr (LoadHistory.key x) 12 = LoadHistory.funct3 x.
Proof.
  unfold LoadHistory.key. rewrite Z.shiftr_lor,Z.shiftr_shiftl_l,Z.sub_diag,Z.shiftl_0_r by lia.
  assert (B:0<=LoadHistory.opcode x <128).
  { unfold LoadHistory.opcode. rewrite bitSlice_alt by lia. unfold bitSlice'. apply Z.mod_pos_bound;lia. }
  rewrite Z.shiftr_div_pow2,Z.div_small,Z.lor_0_r by lia. reflexivity.
Qed.
Lemma width x : StqProtocol.stores (LoadHistory.key x) = true ->
  HumaStore.width (LoadHistory.funct3 x mod 8 mod 4) = StqProtocol.bits (LoadHistory.key x).
Proof.
  rewrite <- key_funct. unfold StqProtocol.stores. rewrite !orb_true_iff,!Z.eqb_eq.
  intros [<- | [<- | <-]];reflexivity.
Qed.
End StqStaReference.
