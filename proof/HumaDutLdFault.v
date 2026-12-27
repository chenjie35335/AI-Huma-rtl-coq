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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutLdEnable HumaDutPriority.
Import LdEnable.
From Huma Require Import HumaDutLdTrace HumaDutCommit HumaDutCsrEvent HumaDutLoadHistory
  HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadAddress HumaDutNpcFetch.
Import LoadLogic.
From Huma Require Import HumaDutReadTree HumaDutReadRoute HumaDutReadZero.
From Huma Require Import HumaDutLdClass.
From Huma Require Import HumaDutLdMask.
Module LdFault.
Section Circuit.
Variables d st : State.
Hypothesis H : observed d st.
Hypothesis L : LdClass.memory st.
Local Notation B := (PhysicalGuard.read d st).
Hypothesis Act : PhysicalGuard.active st.
Hypothesis A : LoadDecode.accepted st = true.
Lemma fetch : B 224154 false /\ B 224101 false.
Proof.
  pose proof (tap_bit _ _ H 208733 42 277 ltac:(vm_compute;auto)) as X208733.
  pose proof (tap_bit _ _ H 209065 160 318 ltac:(vm_compute;auto)) as X209065.
  pose proof (tap_bit _ _ H 209087 162 367 ltac:(vm_compute;auto)) as X209087.
  pose proof (tap_bit _ _ H 224626 190 105 ltac:(vm_compute;auto)) as X224626.
  pose proof (tap_bit _ _ H 208728 160 14 ltac:(vm_compute;auto)) as X208728.
  pose proof (tap_bit _ _ H 104581 105 113 ltac:(vm_compute;auto)) as X104581.
  assert (X209080 : B 209080 (if flag st 208733 then flag st 209065 else true)).
  { apply (compute _ _ H 209080 1 161 437
      (VExprCond (node 208733) (node 209065) (RV.lit 1 1)) _ ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in X208733,X209065.
    rewrite X208733,X209065. destruct (flag st 208733),(flag st 209065);reflexivity. }
  pose proof (gate_and _ _ H 209124 167 90 209080 209087 _ _ ltac:(vm_compute;reflexivity) X209080 X209087) as X209124.
  pose proof (gate_drop _ _ H 209125 191 81 224626 209124 _ _ ltac:(vm_compute;reflexivity) X224626 X209124) as X209125.
  pose proof (gate_neg _ _ H 224094 161 438 209065 _ ltac:(vm_compute;reflexivity) X209065) as X224094.
  pose proof (gate_and _ _ H 224128 162 369 208733 224094 _ _ ltac:(vm_compute;reflexivity) X208733 X224094) as X224128.
  pose proof (gate_and _ _ H 224140 167 92 104581 224128 _ _ ltac:(vm_compute;reflexivity) X104581 X224128) as X224140.
  pose proof (gate_drop _ _ H 224154 190 106 208728 224140 _ _ ltac:(vm_compute;reflexivity) X208728 X224140) as X224154.
  pose proof (gate_and _ _ H 224100 191 82 104581 224626 _ _ ltac:(vm_compute;reflexivity) X104581 X224626) as X224100.
  pose proof (gate_drop _ _ H 224101 193 304 208728 224100 _ _ ltac:(vm_compute;reflexivity) X208728 X224100) as X224101.
  pose proof (proj2 (proj1 (andb_true_iff _ _) A)) as F.
  rewrite (ReadRoute.bit_value _ _ _ _ X209125) in F.
  apply andb_true_iff in F. destruct F as [U V]. apply negb_true_iff in U.
  apply andb_true_iff in V. destruct V as [W _].
  rewrite U, !andb_false_r in X224101. split; [|exact X224101].
  revert X224154. destruct (flag st 208733),(flag st 209065); try discriminate;
    cbn [negb andb];rewrite !andb_false_r;auto.
Qed.
Lemma data :
  let w := LoadDecode.store st in let ok := flag st 212721 in let f := flag st 213711 in
  B 213766 (ok && (f && w)) /\ B 213686 (ok && (f && negb w)) /\
  B 213889 (negb ok && w) /\ B 213830 (negb ok && negb w) /\
  flag st 213849 = negb ok.
Proof.
  intros w ok f.
  destruct (LoadDecode.decode_paths _ _ H Act) as [X209290 [X213086 _]].
  assert (M : LoadDecode.store st || LoadDecode.load st = true)
    by (apply orb_true_iff;destruct L;auto).
  unfold LoadDecode.memory in X209290. unfold LoadDecode.writing in X213086.
  rewrite A,M in X209290. rewrite A in X213086.
  change (B 213086 w) in X213086. change (B 209290 true) in X209290.
  assert (X104581 : B 104581 true) by
    exact (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) (proj1 Act)).
  assert (X213621 : B 213621 (negb w)).
  { apply (compute _ _ H 213621 1 251 339
      (VExprCond (node 213086) (RV.lit 1 0) (RV.lit 1 1)) _ ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in X213086.
    rewrite X213086. destruct w;reflexivity. }
  pose proof (tap_bit _ _ H 208728 160 14 ltac:(vm_compute;auto)) as X208728.
  pose proof (tap_bit _ _ H 212721 828 249 ltac:(vm_compute;auto)) as X212721.
  pose proof (tap_bit _ _ H 213711 828 675 ltac:(vm_compute;auto)) as X213711.
  pose proof (proj1 (proj1 (andb_true_iff _ _) A)) as No. apply negb_true_iff in No.
  rewrite No in X208728.
  assert (Z0 : good d st 1 (RV.lit 1 0) (Z.b2z false)) by (split; [cbn;lia|reflexivity]).
  pose proof (gate_neg _ _ H 213849 828 353 212721 _ ltac:(vm_compute;reflexivity) X212721) as X213849.
  pose proof (gate_and _ _ H 213636 828 785 213711 213621 _ _ ltac:(vm_compute;reflexivity) X213711 X213621) as X213636.
  pose proof (gate_and _ _ H 213716 828 786 213711 213086 _ _ ltac:(vm_compute;reflexivity) X213711 X213086) as X213716.
  pose proof (ReadTree.select_bit _ _ H 213650 828 896 212721 (node 213636) (RV.lit 1 0) _ _ false ltac:(vm_compute;reflexivity) X212721 (ReadTree.good_bit _ _ _ _ X213636) Z0) as X213650.
  pose proof (ReadTree.select_bit _ _ H 213730 828 897 212721 (node 213716) (RV.lit 1 0) _ _ false ltac:(vm_compute;reflexivity) X212721 (ReadTree.good_bit _ _ _ _ X213716) Z0) as X213730.
  pose proof (gate_and _ _ H 213746 829 306 209290 213730 _ _ ltac:(vm_compute;reflexivity) X209290 X213730) as X213746.
  pose proof (gate_and _ _ H 213756 829 880 104581 213746 _ _ ltac:(vm_compute;reflexivity) X104581 X213746) as X213756.
  pose proof (gate_drop _ _ H 213766 830 389 208728 213756 _ _ ltac:(vm_compute;reflexivity) X208728 X213756) as X213766.
  pose proof (gate_and _ _ H 213665 829 305 209290 213650 _ _ ltac:(vm_compute;reflexivity) X209290 X213650) as X213665.
  pose proof (gate_and _ _ H 213675 829 879 104581 213665 _ _ ltac:(vm_compute;reflexivity) X104581 X213665) as X213675.
  pose proof (gate_drop _ _ H 213686 830 388 208728 213675 _ _ ltac:(vm_compute;reflexivity) X208728 X213675) as X213686.
  pose proof (gate_and _ _ H 213860 828 458 213849 213086 _ _ ltac:(vm_compute;reflexivity) X213849 X213086) as X213860.
  pose proof (gate_and _ _ H 213870 828 568 209290 213860 _ _ ltac:(vm_compute;reflexivity) X209290 X213860) as X213870.
  pose proof (gate_and _ _ H 213881 828 677 104581 213870 _ _ ltac:(vm_compute;reflexivity) X104581 X213870) as X213881.
  pose proof (gate_drop _ _ H 213889 828 788 208728 213881 _ _ ltac:(vm_compute;reflexivity) X208728 X213881) as X213889.
  pose proof (gate_and _ _ H 213795 828 457 213849 213621 _ _ ltac:(vm_compute;reflexivity) X213849 X213621) as X213795.
  pose proof (gate_and _ _ H 213805 828 567 209290 213795 _ _ ltac:(vm_compute;reflexivity) X209290 X213795) as X213805.
  pose proof (gate_and _ _ H 213820 828 676 104581 213805 _ _ ltac:(vm_compute;reflexivity) X104581 X213805) as X213820.
  pose proof (gate_drop _ _ H 213830 828 787 208728 213820 _ _ ltac:(vm_compute;reflexivity) X208728 X213820) as X213830.
  unfold ok,f. repeat split; [| | | |exact (ReadRoute.bit_value _ _ _ _ X213849)].
  - destruct (flag st 212721);exact X213766.
  - destruct (flag st 212721);exact X213686.
  - exact X213889.
  - exact X213830.
Qed.
End Circuit.
End LdFault.
