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
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneTally HumaDutRobDoneFree.
Module RobOffers.
Import RobTally RobFree.
Definition permits st i := (offer st i = true /\ flag st 236994 = false) /\ room st i = true.
Section Circuit.
Variables d st:State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Local Notation P := (implies_one d st).
Lemma begin_lane i k p n b q r :
  (i<8)%nat -> located q r b 1 ->
  row_at cells p n = Some (eqn k (VExprBinOp VBinLAnd (raw i) (node b))) ->
  P k (offer st i = true).
Proof.
  intros I L T.
  exists (offer st i && flag st b). split; [|rewrite andb_true_iff;tauto].
  pose proof (tap_bit _ _ H _ _ _ L) as A. pose proof (offered d st H i I) as V.
  apply (compute _ _ H _ _ _ _ _ _ T). unfold ev,RV.resize,RV.cast. cbn [evalExpr].
  unfold ev in V. rewrite V. unfold node. cbn [evalExpr]. unfold PhysicalGuard.read in A.
  rewrite A. destruct (offer st i),(flag st b);reflexivity.
Qed.
Lemma running : P 223835 (flag st 236994=false).
Proof.
  pose proof (CsrIrq.lor d st H 223672 288 211 89879 236994 _ _
    ltac:(vm_compute;reflexivity)
    (tap_bit d st H 89879 287 110 ltac:(vm_compute;auto))
    (tap_bit d st H 236994 849 1022 ltac:(vm_compute;auto))) as X.
  pose proof (CsrIrq.lor d st H 223673 295 221 223672 58619 _ _
    ltac:(vm_compute;reflexivity) X (tap_bit d st H 58619 270 445 ltac:(vm_compute;auto))) as A.
  exists (negb ((flag st 89879 || flag st 236994) || flag st 58619)). split.
  - apply (compute _ _ H 223835 1 296 541 (VExprUniOp VUniNot (node 223673)) _
      ltac:(vm_compute;reflexivity)). unfold ev,RV.resize,RV.cast,node. cbn [evalExpr].
    unfold PhysicalGuard.read in A. rewrite A. destruct ((_ || _) || _);reflexivity.
  - rewrite negb_true_iff,!orb_false_iff. tauto.
Qed.
Lemma paired k p n a b X Y :
  row_at cells p n = Some (eqn k (VExprBinOp VBinLAnd (node a) (node b))) ->
  P a X -> P b Y -> P k (X /\ Y).
Proof.
  intros T [x [A F]] [y [D G]]. exists (x&&y). split.
  - exact (CsrIrq.land _ _ H _ _ _ _ _ _ _ T A D).
  - rewrite andb_true_iff. tauto.
Qed.
Lemma granted i : (i<8)%nat -> P (nth i grant 0) (room st i=true).
Proof. intro I. exists (room st i). split;[apply (grants _ _ H _ I)|auto]. Qed.
Lemma lane0 : P (nth 0 send 0) (permits st 0).
Proof.
  pose proof (begin_lane 0 223700 419 91 220347 417 201 ltac:(lia) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A0.
  pose proof (gate _ _ H 223701 424 16 223700 223307 382 247 _ A0
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A1.
  pose proof (gate _ _ H 223702 427 717 223701 58665 8 987 _ A1
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A2.
  pose proof (paired 223703 431 497 223702 223835 _ _ ltac:(vm_compute;reflexivity) A2 running) as A3.
  pose proof (gate _ _ H 223705 433 661 223703 223704 117 581 _ A3
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A4.
  pose proof (paired 223706 436 949 223705 (nth 0 grant 0) _ _ ltac:(vm_compute;reflexivity) A4 (granted 0 ltac:(lia))) as A5.
  exact A5.
Qed.

Lemma lane1 : P (nth 1 send 0) (permits st 1).
Proof.
  pose proof (begin_lane 1 223715 419 92 220375 417 202 ltac:(lia) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A0.
  pose proof (gate _ _ H 223716 424 17 223715 223357 382 248 _ A0
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A1.
  pose proof (gate _ _ H 223717 427 718 223716 58665 8 987 _ A1
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A2.
  pose proof (paired 223718 431 498 223717 223835 _ _ ltac:(vm_compute;reflexivity) A2 running) as A3.
  pose proof (gate _ _ H 223720 433 662 223718 223719 117 641 _ A3
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A4.
  pose proof (paired 223721 436 950 223720 (nth 1 grant 0) _ _ ltac:(vm_compute;reflexivity) A4 (granted 1 ltac:(lia))) as A5.
  pose proof (gate _ _ H 223729 453 8 223721 223728 451 928 _ A5
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A6.
  exact A6.
Qed.

Lemma lane2 : P (nth 2 send 0) (permits st 2).
Proof.
  pose proof (begin_lane 2 223734 419 93 220404 417 203 ltac:(lia) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A0.
  pose proof (gate _ _ H 223735 424 18 223734 223410 382 249 _ A0
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A1.
  pose proof (gate _ _ H 223736 427 719 223735 58665 8 987 _ A1
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A2.
  pose proof (paired 223737 431 499 223736 223835 _ _ ltac:(vm_compute;reflexivity) A2 running) as A3.
  pose proof (gate _ _ H 223740 433 663 223737 223738 117 651 _ A3
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A4.
  pose proof (paired 223741 436 951 223740 (nth 2 grant 0) _ _ ltac:(vm_compute;reflexivity) A4 (granted 2 ltac:(lia))) as A5.
  pose proof (gate _ _ H 223748 455 297 223741 223747 453 9 _ A5
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A6.
  exact A6.
Qed.

Lemma lane3 : P (nth 3 send 0) (permits st 3).
Proof.
  pose proof (begin_lane 3 223753 419 94 220433 417 204 ltac:(lia) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A0.
  pose proof (gate _ _ H 223754 424 19 223753 223461 382 250 _ A0
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A1.
  pose proof (gate _ _ H 223756 427 720 223754 58665 8 987 _ A1
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A2.
  pose proof (paired 223757 431 500 223756 223835 _ _ ltac:(vm_compute;reflexivity) A2 running) as A3.
  pose proof (gate _ _ H 223759 433 664 223757 223758 117 661 _ A3
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A4.
  pose proof (paired 223760 436 952 223759 (nth 3 grant 0) _ _ ltac:(vm_compute;reflexivity) A4 (granted 3 ltac:(lia))) as A5.
  pose proof (gate _ _ H 223767 455 298 223760 223766 453 10 _ A5
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A6.
  exact A6.
Qed.

Lemma lane4 : P (nth 4 send 0) (permits st 4).
Proof.
  pose proof (begin_lane 4 223773 419 95 220462 417 205 ltac:(lia) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A0.
  pose proof (gate _ _ H 223774 424 20 223773 223513 382 251 _ A0
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A1.
  pose proof (gate _ _ H 223775 427 721 223774 58665 8 987 _ A1
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A2.
  pose proof (paired 223776 431 501 223775 223835 _ _ ltac:(vm_compute;reflexivity) A2 running) as A3.
  pose proof (gate _ _ H 223778 433 665 223776 223777 117 671 _ A3
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A4.
  pose proof (paired 223779 436 953 223778 (nth 4 grant 0) _ _ ltac:(vm_compute;reflexivity) A4 (granted 4 ltac:(lia))) as A5.
  pose proof (gate _ _ H 223786 455 299 223779 223785 453 11 _ A5
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A6.
  exact A6.
Qed.

Lemma lane5 : P (nth 5 send 0) (permits st 5).
Proof.
  pose proof (begin_lane 5 223792 419 96 220490 417 206 ltac:(lia) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A0.
  pose proof (gate _ _ H 223793 424 21 223792 223565 382 252 _ A0
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A1.
  pose proof (gate _ _ H 223794 427 722 223793 58665 8 987 _ A1
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A2.
  pose proof (paired 223795 431 502 223794 223835 _ _ ltac:(vm_compute;reflexivity) A2 running) as A3.
  pose proof (gate _ _ H 223797 433 666 223795 223796 117 681 _ A3
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A4.
  pose proof (paired 223798 436 954 223797 (nth 5 grant 0) _ _ ltac:(vm_compute;reflexivity) A4 (granted 5 ltac:(lia))) as A5.
  pose proof (gate _ _ H 223807 455 300 223798 223806 453 12 _ A5
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A6.
  exact A6.
Qed.

Lemma lane6 : P (nth 6 send 0) (permits st 6).
Proof.
  pose proof (begin_lane 6 223812 419 97 220519 417 207 ltac:(lia) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A0.
  pose proof (gate _ _ H 223813 424 22 223812 223618 382 253 _ A0
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A1.
  pose proof (gate _ _ H 223814 427 723 223813 58665 8 987 _ A1
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A2.
  pose proof (paired 223815 431 503 223814 223835 _ _ ltac:(vm_compute;reflexivity) A2 running) as A3.
  pose proof (gate _ _ H 223817 433 667 223815 223816 117 691 _ A3
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A4.
  pose proof (paired 223818 436 955 223817 (nth 6 grant 0) _ _ ltac:(vm_compute;reflexivity) A4 (granted 6 ltac:(lia))) as A5.
  pose proof (gate _ _ H 223826 455 301 223818 223825 453 13 _ A5
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A6.
  exact A6.
Qed.

Lemma lane7 : P (nth 7 send 0) (permits st 7).
Proof.
  pose proof (begin_lane 7 223832 419 98 220548 417 208 ltac:(lia) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A0.
  pose proof (gate _ _ H 223833 424 23 223832 223670 382 254 _ A0
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A1.
  pose proof (gate _ _ H 223834 427 724 223833 58665 8 987 _ A1
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A2.
  pose proof (paired 223836 431 504 223834 223835 _ _ ltac:(vm_compute;reflexivity) A2 running) as A3.
  pose proof (gate _ _ H 223839 433 668 223836 223837 117 697 _ A3
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A4.
  pose proof (paired 223840 436 956 223839 (nth 7 grant 0) _ _ ltac:(vm_compute;reflexivity) A4 (granted 7 ltac:(lia))) as A5.
  pose proof (gate _ _ H 223847 455 302 223840 223846 453 14 _ A5
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A6.
  exact A6.
Qed.
Theorem eligible i : (i<8)%nat -> take st i = true -> permits st i.
Proof.
  intro I. assert (T:P (nth i send 0) (permits st i)).
  { do 8 (destruct i;[first [exact lane0|exact lane1|exact lane2|exact lane3|exact lane4|exact lane5|exact lane6|exact lane7]|]);lia. }
  destruct T as [x [A X]]. unfold take. rewrite (ReadRoute.bit_value _ _ _ _ A), andb_true_iff.
  tauto.
Qed.
End Circuit.
End RobOffers.
