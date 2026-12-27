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
From Huma Require Import HumaDutExMul HumaDutExMulMask.
Module ExMulWinner.
Import ExMulMask.
Lemma read_word d st (H:observed d st) l w x : atwidth l w ->
  Select.good d st w (op l) x -> word st (id l) = x.
Proof.
  intros T [_ V]. change (rd d st (id l) = value w x) in V.
  rewrite (proj1 (typed _ _ H _ _ _ _ T)) in V. unfold word. rewrite V. reflexivity.
Qed.
Definition packet53197 := (Cat (Cat (pin 56672 339 143 1) (Cat (sub 56669 333 390 79 47 32) (Lit 7 0))) (Cat (Cat (sub 56669 333 390 79 0 40) (Lit 5 14)) (Cat (sub 56669 333 390 79 40 7) (Lit 101 0)))).
Lemma row53197 : stage 193 mask193 (L 53197 352 178) packet53197 (gate 53194 0).
Proof. vm_compute; repeat constructor; discriminate. Qed.
Definition packet53198 := (Cat (Cat (Cat (pin 52753 296 93 1) (pin 54070 365 101 32)) (Cat (Lit 7 0) (pin 236561 849 589 7))) (Cat (Cat (Cat (Cat (pin 236560 849 588 1) (pin 52754 23 729 32)) (Cat (pin 236575 849 603 5) (pin 236578 849 606 7))) (Cat (Cat (pin 236577 849 605 1) (Lit 34 0)) (Cat (pin 236558 849 586 5) (pin 236565 849 593 6)))) (Cat (Cat (Cat (pin 236576 849 604 32) (pin 236566 849 594 1)) (Cat (pin 236569 849 597 3) (sub 236570 849 598 7 2 5))) (Cat (Cat (pin 236572 849 600 1) (pin 236585 849 613 6)) (Cat (pin 236584 849 612 1) (pin 236574 849 602 6)))))).
Lemma row53198 : stage 193 mask193 (L 53198 377 93) packet53198 (gate 53194 1).
Proof. vm_compute; repeat constructor; discriminate. Qed.
Definition packet53200 := (Cat (Cat (pin 52768 296 94 1) (Cat (Lit 39 0) (pin 236677 849 705 7))) (Cat (Cat (Cat (Cat (pin 236676 849 704 1) (pin 52769 23 730 32)) (Cat (pin 236691 849 719 5) (pin 236694 849 722 7))) (Cat (Cat (pin 236693 849 721 1) (Lit 34 0)) (Cat (pin 236674 849 702 5) (pin 236681 849 709 6)))) (Cat (Cat (Cat (pin 236692 849 720 32) (pin 236682 849 710 1)) (Cat (pin 236685 849 713 3) (sub 236686 849 714 7 2 5))) (Cat (Cat (pin 236688 849 716 1) (pin 236701 849 729 6)) (Cat (pin 236700 849 728 1) (pin 236690 849 718 6)))))).
Lemma row53200 : stage 193 mask193 (L 53200 352 179) packet53200 (gate 53194 2).
Proof. vm_compute; repeat constructor; discriminate. Qed.
Theorem winner53201 d st (H:observed d st) : flag st 56672 = true ->
  word st 53201 = data st packet53197.
Proof.
  intro M. pose proof (ExMul.p0 _ _ H M) as P. unfold rd in P.
  assert (S0:ev d st (gate 53194 0) = value 1 (Z.b2z true)).
  { unfold ev,gate,node. cbn [evalExpr]. rewrite P. reflexivity. }
  pose proof (masked _ _ H 193 _ _ _ _ _ ltac:(lia) (expand193 d st) row53197 S0) as A0.
  assert (S1:ev d st (gate 53194 1) = value 1 (Z.b2z false)).
  { unfold ev,gate,node. cbn [evalExpr]. rewrite P. reflexivity. }
  pose proof (masked _ _ H 193 _ _ _ _ _ ltac:(lia) (expand193 d st) row53198 S1) as A1.
  assert (S2:ev d st (gate 53194 2) = value 1 (Z.b2z false)).
  { unfold ev,gate,node. cbn [evalExpr]. rewrite P. reflexivity. }
  pose proof (masked _ _ H 193 _ _ _ _ _ ltac:(lia) (expand193 d st) row53200 S2) as A2.
  pose proof (merge _ _ H 193 (L 53199 379 184) (L 53197 352 178) (L 53198 377 93) _ ltac:(lia)
    ltac:(vm_compute;reflexivity) A0 A1) as F.
  pose proof (merge _ _ H 193 (L 53201 380 774) (L 53199 379 184) (L 53200 352 179) _ ltac:(lia)
    ltac:(vm_compute;reflexivity) F A2) as J.
  exact (read_word _ _ H (L 53201 380 774) 193 _ ltac:(vm_compute;auto) J).
Qed.
Definition packet53216 := (Cat (Cat (pin 56756 339 154 1) (Cat (sub 56752 333 392 79 47 32) (Lit 7 0))) (Cat (Cat (sub 56752 333 392 79 0 40) (Lit 5 14)) (Cat (sub 56752 333 392 79 40 7) (Lit 101 0)))).
Lemma row53216 : stage 193 mask193 (L 53216 352 184) packet53216 (gate 53214 0).
Proof. vm_compute; repeat constructor; discriminate. Qed.
Definition packet53217 := (Cat (Cat (Cat (pin 52840 296 98 1) (pin 55059 365 103 32)) (Cat (Lit 7 0) (pin 236793 849 821 7))) (Cat (Cat (Cat (Cat (pin 236792 849 820 1) (pin 52841 23 734 32)) (Cat (pin 236807 849 835 5) (pin 236810 849 838 7))) (Cat (Cat (pin 236809 849 837 1) (Lit 34 0)) (Cat (pin 236790 849 818 5) (pin 236797 849 825 6)))) (Cat (Cat (Cat (pin 236808 849 836 32) (pin 236798 849 826 1)) (Cat (pin 236801 849 829 3) (sub 236802 849 830 7 2 5))) (Cat (Cat (pin 236804 849 832 1) (pin 236817 849 845 6)) (Cat (pin 236816 849 844 1) (pin 236806 849 834 6)))))).
Lemma row53217 : stage 193 mask193 (L 53217 377 115) packet53217 (gate 53214 1).
Proof. vm_compute; repeat constructor; discriminate. Qed.
Theorem winner53218 d st (H:observed d st) : flag st 56756 = true ->
  word st 53218 = data st packet53216.
Proof.
  intro M. pose proof (ExMul.p2 _ _ H M) as P. unfold rd in P.
  assert (S0:ev d st (gate 53214 0) = value 1 (Z.b2z true)).
  { unfold ev,gate,node. cbn [evalExpr]. rewrite P. reflexivity. }
  pose proof (masked _ _ H 193 _ _ _ _ _ ltac:(lia) (expand193 d st) row53216 S0) as A0.
  assert (S1:ev d st (gate 53214 1) = value 1 (Z.b2z false)).
  { unfold ev,gate,node. cbn [evalExpr]. rewrite P. reflexivity. }
  pose proof (masked _ _ H 193 _ _ _ _ _ ltac:(lia) (expand193 d st) row53217 S1) as A1.
  pose proof (merge _ _ H 193 (L 53218 379 186) (L 53216 352 184) (L 53217 377 115) _ ltac:(lia)
    ltac:(vm_compute;reflexivity) A0 A1) as F.
  exact (read_word _ _ H (L 53218 379 186) 193 _ ltac:(vm_compute;auto) F).
Qed.
Definition packet56667 := (Cat (pin 236937 849 965 32) (Cat (Cat (pin 236938 849 966 7) (pin 236936 849 964 7)) (Cat (pin 236935 849 963 1) (pin 56650 23 744 32)))).
Lemma row56667 : stage 79 mask79 (L 56667 329 380) packet56667 (gate 56665 0).
Proof. vm_compute; repeat constructor; discriminate. Qed.
Definition packet56668 := (Cat (pin 236942 849 970 32) (Cat (Cat (pin 236943 849 971 7) (pin 236941 849 969 7)) (Cat (pin 236940 849 968 1) (pin 56661 23 745 32)))).
Lemma row56668 : stage 79 mask79 (L 56668 329 381) packet56668 (gate 56665 1).
Proof. vm_compute; repeat constructor; discriminate. Qed.
Theorem winner56669 d st (H:observed d st) : flag st 56645 = true ->
  word st 56669 = data st packet56667.
Proof.
  intro M. pose proof (ExMul.pipe0 _ _ H M) as P. unfold rd in P.
  assert (S0:ev d st (gate 56665 0) = value 1 (Z.b2z true)).
  { unfold ev,gate,node. cbn [evalExpr]. rewrite P. reflexivity. }
  pose proof (masked _ _ H 79 _ _ _ _ _ ltac:(lia) (expand79 d st) row56667 S0) as A0.
  assert (S1:ev d st (gate 56665 1) = value 1 (Z.b2z false)).
  { unfold ev,gate,node. cbn [evalExpr]. rewrite P. reflexivity. }
  pose proof (masked _ _ H 79 _ _ _ _ _ ltac:(lia) (expand79 d st) row56668 S1) as A1.
  pose proof (merge _ _ H 79 (L 56669 333 390) (L 56667 329 380) (L 56668 329 381) _ ltac:(lia)
    ltac:(vm_compute;reflexivity) A0 A1) as F.
  exact (read_word _ _ H (L 56669 333 390) 79 _ ltac:(vm_compute;auto) F).
Qed.
Definition packet56750 := (Cat (pin 236950 849 978 32) (Cat (Cat (pin 236951 849 979 7) (pin 236949 849 977 7)) (Cat (pin 236948 849 976 1) (pin 56733 23 747 32)))).
Lemma row56750 : stage 79 mask79 (L 56750 329 383) packet56750 (gate 56748 0).
Proof. vm_compute; repeat constructor; discriminate. Qed.
Definition packet56751 := (Cat (pin 236955 849 983 32) (Cat (Cat (pin 236956 849 984 7) (pin 236954 849 982 7)) (Cat (pin 236953 849 981 1) (pin 56745 23 748 32)))).
Lemma row56751 : stage 79 mask79 (L 56751 329 384) packet56751 (gate 56748 1).
Proof. vm_compute; repeat constructor; discriminate. Qed.
Theorem winner56752 d st (H:observed d st) : flag st 56729 = true ->
  word st 56752 = data st packet56750.
Proof.
  intro M. pose proof (ExMul.pipe2 _ _ H M) as P. unfold rd in P.
  assert (S0:ev d st (gate 56748 0) = value 1 (Z.b2z true)).
  { unfold ev,gate,node. cbn [evalExpr]. rewrite P. reflexivity. }
  pose proof (masked _ _ H 79 _ _ _ _ _ ltac:(lia) (expand79 d st) row56750 S0) as A0.
  assert (S1:ev d st (gate 56748 1) = value 1 (Z.b2z false)).
  { unfold ev,gate,node. cbn [evalExpr]. rewrite P. reflexivity. }
  pose proof (masked _ _ H 79 _ _ _ _ _ ltac:(lia) (expand79 d st) row56751 S1) as A1.
  pose proof (merge _ _ H 79 (L 56752 333 392) (L 56750 329 383) (L 56751 329 384) _ ltac:(lia)
    ltac:(vm_compute;reflexivity) A0 A1) as F.
  exact (read_word _ _ H (L 56752 333 392) 79 _ ltac:(vm_compute;auto) F).
Qed.
End ExMulWinner.
