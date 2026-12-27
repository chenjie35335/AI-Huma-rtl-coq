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
From Huma Require Import HumaDutExMulMask HumaDutExMulWinner HumaDutExMulResult HumaDutStatusBits.
From Huma Require Import HumaDutExAluWinner HumaDutExAluArb.
Import ExMulMask StatusBits ExAluWinner.
Definition candidate1 := fmt (pin 52804 296 96 1)
  (pin 54558 365 102 32)
  (pin 236735 849 763 7)
  (pin 236734 849 762 1)
  (pin 52805 23 732 32)
  (Cat (pin 236749 849 777 5) (pin 236752 849 780 7))
  (Cat (Cat (pin 236751 849 779 1) (Lit 34 0)) (Cat (pin 236732 849 760 5) (pin 236739 849 767 6)))
  (Cat (Cat (Cat (pin 236750 849 778 32) (pin 236740 849 768 1)) (Cat (pin 236743 849 771 3) (sub 236744 849 772 7 2 5))) (Cat (Cat (pin 236746 849 774 1) (pin 236759 849 787 6)) (Cat (pin 236758 849 786 1) (pin 236748 849 776 6)))).
Lemma projection1 d st (H:observed d st) :
  fields (data st candidate1) (word st 54558) (word st 236735) (word st 236734).
Proof.
  exact (split_fields st (pin 52804 296 96 1) (pin 54558 365 102 32) (pin 236735 849 763 7) (pin 236734 849 762 1) (pin 52805 23 732 32) (Cat (pin 236749 849 777 5) (pin 236752 849 780 7)) (Cat (Cat (pin 236751 849 779 1) (Lit 34 0)) (Cat (pin 236732 849 760 5) (pin 236739 849 767 6))) (Cat (Cat (Cat (pin 236750 849 778 32) (pin 236740 849 768 1)) (Cat (pin 236743 849 771 3) (sub 236744 849 772 7 2 5))) (Cat (Cat (pin 236746 849 774 1) (pin 236759 849 787 6)) (Cat (pin 236758 849 786 1) (pin 236748 849 776 6))))
    eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
    (proj1 (PhysicalPc.get _ _ H 54558 32 365 102 ltac:(vm_compute;auto))) (proj1 (PhysicalPc.get _ _ H 236735 7 849 763 ltac:(vm_compute;auto))) (proj1 (PhysicalPc.get _ _ H 236734 1 849 762 ltac:(vm_compute;auto)))).
Qed.
Definition lane1 : ArbIssue.lane := (Channel 1 (L 255981 862 1249) (L 256000 862 1268),
  ArbKill.Request (L 53438 380 778) (Tap 53210 193 (Some 145) 379 185) (Tap 53210 193 (Some 113) 379 185)
    (L 34888 383 332) (L 34889 384 185) (L 34890 380 776) (L 34891 383 331) (L 34892 384 184) (L 34893 386 171) (L 34894 388 228)).
Lemma lane1_position : nth_error ArbIssue.lanes 8 = Some lane1. Proof. reflexivity. Qed.
Lemma result1 d st : observed d st -> flag st 53439=false ->
  word st 53440 = field (word st 53210) 160 32.
Proof.
  intros H S. pose proof (ArbExec.path d st lane1
    (ArbExec.Route (ArbExec.packed 53210 379 185 146) (L 53440 380 779) (L 53439 301 175)
      ArbExec.bypass (ArbExec.packed 53210 379 185 160))
    H ltac:(vm_compute;repeat constructor;discriminate)) as Q.
  change (word st 53440 = if flag st 53439 then word st 57202 else field (word st 53210) 160 32) in Q.
  now rewrite S in Q.
Qed.
Definition other1 := (Cat (pin 56811 315 301 1) (Cat (Cat (Cat (pin 56877 104 610 32) (Lit 7 0)) (Cat (pin 236907 849 935 7) (pin 236906 849 934 1))) (Cat (Cat (pin 56818 23 746 32) (Lit 5 15)) (Cat (pin 236908 849 936 7) (Lit 101 0))))).
Lemma peer1 : stage 193 mask193 (L 53208 333 394) other1 (ExMulMask.gate 53206 0).
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma main1 : stage 193 mask193 (L 53209 377 104) candidate1 (ExMulMask.gate 53206 1).
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma path1 d st : observed d st -> flag st 52804=true -> flag st 56811=false ->
  word st 53440=word st 54558 /\ field (word st 53210) 146 7=word st 236735 /\
  field (word st 53210) 145 1=word st 236734 /\ PhysicalGuard.read d st 53207 true.
Proof.
  intros H M N.
  destruct (ExAluArb.grant _ _ H (L 52804 296 96) (L 56811 315 301) (L 53204 322 698) (L 53205 325 124) (L 53206 329 394) (L 53207 322 699)
    ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;repeat constructor)
    ltac:(vm_compute;reflexivity) M N) as [P B].
  assert (S:flag st 53439=false) by (rewrite (ArbInteger.exact_select _ _ H);reflexivity).
  pose proof (ExAluArb.winner _ _ H 53206 2 (L 53210 379 185) _ _ _ _ ltac:(auto)
     peer1 main1 ltac:(vm_compute;reflexivity) P) as J.
  pose proof (ExMulWinner.read_word _ _ H (L 53210 379 185) 193 _ ltac:(vm_compute;auto) J) as X.
  change (word st 53210=data st candidate1) in X.
  rewrite (result1 _ _ H S),X. destruct (projection1 _ _ H) as [D [E F0]].
  exact (conj D (conj E (conj F0 B))).
Qed.
