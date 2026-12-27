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
Definition candidate3 := fmt (pin 52877 296 100 1)
  (pin 55547 365 104 32)
  (pin 236851 849 879 7)
  (pin 236850 849 878 1)
  (pin 52878 23 736 32)
  (Cat (pin 236865 849 893 5) (pin 236868 849 896 7))
  (Cat (Cat (pin 236867 849 895 1) (Lit 34 0)) (Cat (pin 236848 849 876 5) (pin 236855 849 883 6)))
  (Cat (Cat (Cat (pin 236866 849 894 32) (pin 236856 849 884 1)) (Cat (pin 236859 849 887 3) (sub 236860 849 888 7 2 5))) (Cat (Cat (pin 236862 849 890 1) (pin 236875 849 903 6)) (Cat (pin 236874 849 902 1) (pin 236864 849 892 6)))).
Lemma projection3 d st (H:observed d st) :
  fields (data st candidate3) (word st 55547) (word st 236851) (word st 236850).
Proof.
  exact (split_fields st (pin 52877 296 100 1) (pin 55547 365 104 32) (pin 236851 849 879 7) (pin 236850 849 878 1) (pin 52878 23 736 32) (Cat (pin 236865 849 893 5) (pin 236868 849 896 7)) (Cat (Cat (pin 236867 849 895 1) (Lit 34 0)) (Cat (pin 236848 849 876 5) (pin 236855 849 883 6))) (Cat (Cat (Cat (pin 236866 849 894 32) (pin 236856 849 884 1)) (Cat (pin 236859 849 887 3) (sub 236860 849 888 7 2 5))) (Cat (Cat (pin 236862 849 890 1) (pin 236875 849 903 6)) (Cat (pin 236874 849 902 1) (pin 236864 849 892 6))))
    eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
    (proj1 (PhysicalPc.get _ _ H 55547 32 365 104 ltac:(vm_compute;auto))) (proj1 (PhysicalPc.get _ _ H 236851 7 849 879 ltac:(vm_compute;auto))) (proj1 (PhysicalPc.get _ _ H 236850 1 849 878 ltac:(vm_compute;auto)))).
Qed.
Definition lane3 : ArbIssue.lane := (Channel 3 (L 255983 862 1251) (L 256002 862 1270),
  ArbKill.Request (L 53445 381 170) (Tap 53226 193 (Some 145) 379 187) (Tap 53226 193 (Some 113) 379 187)
    (L 34905 383 594) (L 34906 384 191) (L 34907 381 168) (L 34908 383 593) (L 34909 384 190) (L 34910 386 175) (L 34911 388 230)).
Lemma lane3_position : nth_error ArbIssue.lanes 6 = Some lane3. Proof. reflexivity. Qed.
Lemma result3 d st : observed d st -> flag st 53446=false ->
  word st 53447 = field (word st 53226) 160 32.
Proof.
  intros H S. pose proof (ArbExec.path d st lane3
    (ArbExec.Route (ArbExec.packed 53226 379 187 146) (L 53447 381 171) (L 53446 301 177)
      ArbExec.bypass (ArbExec.packed 53226 379 187 160))
    H ltac:(vm_compute;repeat constructor;discriminate)) as Q.
  change (word st 53447 = if flag st 53446 then word st 57202 else field (word st 53226) 160 32) in Q.
  now rewrite S in Q.
Qed.
Definition other3 := (Cat (pin 56890 315 304 1) (Cat (Cat (Cat (pin 56956 104 611 32) (Lit 7 0)) (Cat (pin 236920 849 948 7) (pin 236919 849 947 1))) (Cat (Cat (pin 56898 23 749 32) (Lit 5 15)) (Cat (pin 236921 849 949 7) (Lit 101 0))))).
Lemma peer3 : stage 193 mask193 (L 53224 334 0) other3 (ExMulMask.gate 53222 0).
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma main3 : stage 193 mask193 (L 53225 377 126) candidate3 (ExMulMask.gate 53222 1).
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma path3 d st : observed d st -> flag st 52877=true -> flag st 56890=false ->
  word st 53447=word st 55547 /\ field (word st 53226) 146 7=word st 236851 /\
  field (word st 53226) 145 1=word st 236850 /\ PhysicalGuard.read d st 53223 true.
Proof.
  intros H M N.
  destruct (ExAluArb.grant _ _ H (L 52877 296 100) (L 56890 315 304) (L 53219 322 702) (L 53220 325 147) (L 53222 329 415) (L 53223 322 703)
    ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;repeat constructor)
    ltac:(vm_compute;reflexivity) M N) as [P B].
  assert (S:flag st 53446=false) by (rewrite (ArbInteger.exact_select _ _ H);reflexivity).
  pose proof (ExAluArb.winner _ _ H 53222 2 (L 53226 379 187) _ _ _ _ ltac:(auto)
     peer3 main3 ltac:(vm_compute;reflexivity) P) as J.
  pose proof (ExMulWinner.read_word _ _ H (L 53226 379 187) 193 _ ltac:(vm_compute;auto) J) as X.
  change (word st 53226=data st candidate3) in X.
  rewrite (result3 _ _ H S),X. destruct (projection3 _ _ H) as [D [E F0]].
  exact (conj D (conj E (conj F0 B))).
Qed.
