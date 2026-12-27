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
From Huma Require Import HumaDutExAluWinner.
Import ExMulMask StatusBits ExAluWinner.
Definition candidate4 := fmt (pin 52898 296 101 1)
  (pin 56035 365 105 32)
  (pin 236880 849 908 7)
  (pin 236879 849 907 1)
  (pin 52899 23 737 32)
  (Cat (pin 236894 849 922 5) (pin 236897 849 925 7))
  (Cat (Cat (pin 236896 849 924 1) (Lit 34 0)) (Cat (pin 236877 849 905 5) (pin 236884 849 912 6)))
  (Cat (Cat (Cat (pin 236895 849 923 32) (pin 236885 849 913 1)) (Cat (pin 236888 849 916 3) (sub 236889 849 917 7 2 5))) (Cat (Cat (pin 236891 849 919 1) (pin 236904 849 932 6)) (Cat (pin 236903 849 931 1) (pin 236893 849 921 6)))).
Lemma projection4 d st (H:observed d st) :
  fields (data st candidate4) (word st 56035) (word st 236880) (word st 236879).
Proof.
  exact (split_fields st (pin 52898 296 101 1) (pin 56035 365 105 32) (pin 236880 849 908 7) (pin 236879 849 907 1) (pin 52899 23 737 32) (Cat (pin 236894 849 922 5) (pin 236897 849 925 7)) (Cat (Cat (pin 236896 849 924 1) (Lit 34 0)) (Cat (pin 236877 849 905 5) (pin 236884 849 912 6))) (Cat (Cat (Cat (pin 236895 849 923 32) (pin 236885 849 913 1)) (Cat (pin 236888 849 916 3) (sub 236889 849 917 7 2 5))) (Cat (Cat (pin 236891 849 919 1) (pin 236904 849 932 6)) (Cat (pin 236903 849 931 1) (pin 236893 849 921 6))))
    eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
    (proj1 (PhysicalPc.get _ _ H 56035 32 365 105 ltac:(vm_compute;auto))) (proj1 (PhysicalPc.get _ _ H 236880 7 849 908 ltac:(vm_compute;auto))) (proj1 (PhysicalPc.get _ _ H 236879 1 849 907 ltac:(vm_compute;auto)))).
Qed.
Definition lane4 : ArbIssue.lane := (Channel 4 (L 255984 862 1252) (L 256003 862 1271),
  ArbKill.Request (L 53448 379 191) (Tap 53232 193 (Some 145) 378 5) (Tap 53232 193 (Some 113) 378 5)
    (L 34913 381 303) (L 34914 383 725) (L 34915 379 189) (L 34916 381 302) (L 34917 383 724) (L 34918 384 193) (L 34919 386 177)).
Lemma lane4_position : nth_error ArbIssue.lanes 5 = Some lane4. Proof. reflexivity. Qed.
Lemma result4 d st : observed d st -> flag st 53450=false ->
  word st 53451 = field (word st 53232) 160 32.
Proof.
  intros H S. pose proof (ArbExec.path d st lane4
    (ArbExec.Route (ArbExec.packed 53232 378 5 146) (L 53451 380 142) (L 53450 301 178)
      ArbExec.bypass (ArbExec.packed 53232 378 5 160))
    H ltac:(vm_compute;repeat constructor;discriminate)) as Q.
  change (word st 53451 = if flag st 53450 then word st 57202 else field (word st 53232) 160 32) in Q.
  now rewrite S in Q.
Qed.
Lemma path4 d st : observed d st -> flag st 52898=true ->
  word st 53451=word st 56035 /\ field (word st 53232) 146 7=word st 236880 /\
  field (word st 53232) 145 1=word st 236879.
Proof.
  intros H M.
  pose proof (winner _ _ H (L 52898 296 101) (L 53228 296 949) (L 53229 301 234) (L 53230 304 361) (L 53232 378 5) candidate4
    ltac:(vm_compute;repeat constructor) ltac:(vm_compute;auto)
    ltac:(vm_compute;repeat constructor;discriminate) M) as X.
  change (word st 53232=data st candidate4) in X.
  rewrite (result4 _ _ H ltac:(rewrite (ArbInteger.exact_select _ _ H);reflexivity)),X.
  exact (projection4 _ _ H).
Qed.
