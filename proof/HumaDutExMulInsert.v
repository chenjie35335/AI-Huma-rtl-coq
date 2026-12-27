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
From Huma Require Import HumaDutArbGate HumaDutExMulWinner HumaDutExMulMask HumaDutExMulResult HumaDutExMulCore HumaDutStatusBits.
From Huma Require HumaMul.
Module ExMulInsert.
Import ExMulMask ExMulResult StatusBits.
Definition mask80 e := double 4 (double 2 (double 1 e)).
Definition fill80 e := join 80 64 (double 8 (mask80 e)) (double 32 (fill e)).
Record slot := Slot {
  old:packet; younger:packet; fresh:packet;
  stim0:link; stim1:link; push:link; lane0:link; lane1:link; entry:link; merged:link; next:link }.
Definition branch k e s := atwidth s 1 /\ stage 80 fill80 k e (op s).
Definition valid_slot q :=
  branch (lane0 q) (old q) (stim0 q) /\ branch (lane1 q) (younger q) (stim1 q) /\
  branch (entry q) (fresh q) (push q) /\
  drives (merged q) 80 (VExprBinOp VBinBOr (op (lane0 q)) (op (lane1 q))) /\
  drives (next q) 80 (VExprBinOp VBinBOr (op (merged q)) (op (entry q))) /\
  atwidth (next q) 80.
Definition injected st q :=
  flag st (id (stim0 q)) = false /\ flag st (id (stim1 q)) = false /\ flag st (id (push q)) = true.
Definition packet80 x y a b c :=
  parts (parts x a 32 7) (parts (parts y b 7 1) (parts c 0 32 1) 8 33) 39 41.
Lemma projection80 x y a b c : 0<=x<2^32 -> 0<=y<2^7 ->
  field (packet80 x y a b c) 48 32 = x /\ field (packet80 x y a b c) 34 7 = y.
Proof.
  intros X Y. unfold packet80. split; apply field_ext;try lia; intros i I;
    repeat (rewrite part_bit by lia;
      match goal with |- context [ ?a <? ?b ] => destruct (a <? b) eqn:D;
        [apply Z.ltb_lt in D|apply Z.ltb_ge in D];try lia;clear D end);
    f_equal;lia.
Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma expand80 : expand d st 80 fill80.
Proof.
  intros e b T. pose proof (ArbGate.expand d st e b T) as V.
  pose proof (Pack.evaluate_join d st 32 _ _ _ _ ltac:(lia) V V) as P.
  pose proof (Pack.evaluate_join d st 1 _ _ _ _ ltac:(lia) T T) as Q.
  pose proof (Pack.evaluate_join d st 2 _ _ _ _ ltac:(lia) Q Q) as R.
  pose proof (Pack.evaluate_join d st 4 _ _ _ _ ltac:(lia) R R) as S.
  pose proof (Pack.evaluate_join d st 8 _ _ _ _ ltac:(lia) S S) as U.
  pose proof (join_value d st 16 64 _ _ _ _ ltac:(lia) ltac:(lia) U P) as Y.
  destruct b;exact Y.
Qed.
Lemma gated k e s b : branch k e s -> flag st (id s) = b ->
  Select.good d st 80 (op k) (if b then data st e else 0).
Proof.
  intros [A T] <-. exact (masked _ _ H 80 _ _ _ _ _ ltac:(lia) expand80 T (tap_bit _ _ H _ _ _ A)).
Qed.
Lemma selected q : valid_slot q -> injected st q -> word st (id (next q)) = data st (fresh q).
Proof.
  intros (A & B & C & D & F & T) [X [Y Z]].
  pose proof (merge _ _ H 80 _ _ _ _ ltac:(lia) D (gated _ _ _ _ A X) (gated _ _ _ _ B Y)) as [_ P].
  destruct (gated _ _ _ _ C Z) as [U Q].
  apply (HumaDutExMulWinner.ExMulWinner.read_word _ _ H _ 80 _ T).
  split;[exact U|]. apply (Frame.compute _ _ H _ _ _ _ _ _ F). apply Pack.resize_same;[lia|exact U|].
  unfold ev. cbn [evalExpr]. fold (ev d st). rewrite P,Q.
  change (value 80 (Z.lor 0 ((data st (fresh q) mod 2^80) mod 2^80)) = value 80 (data st (fresh q))).
  rewrite Z.lor_0_l,Z.mod_mod,(Z.mod_small _ _ U) by lia. reflexivity.
Qed.
End Run.
Definition slot00 := Slot
  (Cat (Cat (pin 236937 849 965 32) (pin 236938 849 966 7)) (Cat (Cat (pin 236936 849 964 7) (pin 236935 849 963 1)) (Cat (pin 56650 23 744 32) (pin 56649 32 399 1))))
  (Cat (Cat (pin 236942 849 970 32) (pin 236943 849 971 7)) (Cat (Cat (pin 236941 849 969 7) (pin 236940 849 968 1)) (Cat (pin 56661 23 745 32) (pin 56660 32 400 1))))
  (Cat (Cat (pin 324545 118 335 32) (pin 236259 849 287 7)) (Cat (Cat (pin 236242 849 270 7) (pin 236241 849 269 1)) (Cat (pin 52739 23 728 32) (Lit 1 0))))
  (L 56689 358 127) (L 56691 360 454) (L 56694 360 452) (L 56695 359 88) (L 56696 365 115) (L 56698 365 113) (L 56697 378 23) (L 56699 380 147).
Lemma valid00 : valid_slot slot00. Proof. vm_compute;repeat constructor;discriminate. Qed.
Definition slot01 := Slot
  (Cat (Cat (pin 236937 849 965 32) (pin 236938 849 966 7)) (Cat (Cat (pin 236936 849 964 7) (pin 236935 849 963 1)) (Cat (pin 56650 23 744 32) (pin 56649 32 399 1))))
  (Cat (Cat (pin 236942 849 970 32) (pin 236943 849 971 7)) (Cat (Cat (pin 236941 849 969 7) (pin 236940 849 968 1)) (Cat (pin 56661 23 745 32) (pin 56660 32 400 1))))
  (Cat (Cat (pin 324545 118 335 32) (pin 236259 849 287 7)) (Cat (Cat (pin 236242 849 270 7) (pin 236241 849 269 1)) (Cat (pin 52739 23 728 32) (Lit 1 0))))
  (L 56701 358 128) (L 56704 360 455) (L 56706 360 453) (L 56707 359 89) (L 56708 365 117) (L 56710 365 114) (L 56709 378 24) (L 56711 380 148).
Lemma valid01 : valid_slot slot01. Proof. vm_compute;repeat constructor;discriminate. Qed.
Definition slot20 := Slot
  (Cat (Cat (pin 236950 849 978 32) (pin 236951 849 979 7)) (Cat (Cat (pin 236949 849 977 7) (pin 236948 849 976 1)) (Cat (pin 56733 23 747 32) (pin 56732 32 401 1))))
  (Cat (Cat (pin 236955 849 983 32) (pin 236956 849 984 7)) (Cat (Cat (pin 236954 849 982 7) (pin 236953 849 981 1)) (Cat (pin 56745 23 748 32) (pin 56744 32 402 1))))
  (Cat (Cat (pin 324233 118 348 32) (pin 236781 849 809 7)) (Cat (Cat (pin 236764 849 792 7) (pin 236763 849 791 1)) (Cat (pin 52826 23 733 32) (Lit 1 0))))
  (L 56774 358 131) (L 56776 360 459) (L 56778 360 457) (L 56779 359 92) (L 56780 365 123) (L 56782 365 121) (L 56781 378 28) (L 56783 380 150).
Lemma valid20 : valid_slot slot20. Proof. vm_compute;repeat constructor;discriminate. Qed.
Definition slot21 := Slot
  (Cat (Cat (pin 236950 849 978 32) (pin 236951 849 979 7)) (Cat (Cat (pin 236949 849 977 7) (pin 236948 849 976 1)) (Cat (pin 56733 23 747 32) (pin 56732 32 401 1))))
  (Cat (Cat (pin 236955 849 983 32) (pin 236956 849 984 7)) (Cat (Cat (pin 236954 849 982 7) (pin 236953 849 981 1)) (Cat (pin 56745 23 748 32) (pin 56744 32 402 1))))
  (Cat (Cat (pin 324233 118 348 32) (pin 236781 849 809 7)) (Cat (Cat (pin 236764 849 792 7) (pin 236763 849 791 1)) (Cat (pin 52826 23 733 32) (Lit 1 0))))
  (L 56787 358 132) (L 56789 360 460) (L 56791 360 458) (L 56792 359 93) (L 56793 365 125) (L 56795 365 122) (L 56794 378 29) (L 56796 380 151).
Lemma valid21 : valid_slot slot21. Proof. vm_compute;repeat constructor;discriminate. Qed.
End ExMulInsert.
