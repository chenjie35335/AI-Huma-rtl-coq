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
Definition candidate2 := fmt (pin 52840 296 98 1)
  (pin 55059 365 103 32)
  (pin 236793 849 821 7)
  (pin 236792 849 820 1)
  (pin 52841 23 734 32)
  (Cat (pin 236807 849 835 5) (pin 236810 849 838 7))
  (Cat (Cat (pin 236809 849 837 1) (Lit 34 0)) (Cat (pin 236790 849 818 5) (pin 236797 849 825 6)))
  (Cat (Cat (Cat (pin 236808 849 836 32) (pin 236798 849 826 1)) (Cat (pin 236801 849 829 3) (sub 236802 849 830 7 2 5))) (Cat (Cat (pin 236804 849 832 1) (pin 236817 849 845 6)) (Cat (pin 236816 849 844 1) (pin 236806 849 834 6)))).
Lemma projection2 d st (H:observed d st) :
  fields (data st candidate2) (word st 55059) (word st 236793) (word st 236792).
Proof.
  exact (split_fields st (pin 52840 296 98 1) (pin 55059 365 103 32) (pin 236793 849 821 7) (pin 236792 849 820 1) (pin 52841 23 734 32) (Cat (pin 236807 849 835 5) (pin 236810 849 838 7)) (Cat (Cat (pin 236809 849 837 1) (Lit 34 0)) (Cat (pin 236790 849 818 5) (pin 236797 849 825 6))) (Cat (Cat (Cat (pin 236808 849 836 32) (pin 236798 849 826 1)) (Cat (pin 236801 849 829 3) (sub 236802 849 830 7 2 5))) (Cat (Cat (pin 236804 849 832 1) (pin 236817 849 845 6)) (Cat (pin 236816 849 844 1) (pin 236806 849 834 6))))
    eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
    (proj1 (PhysicalPc.get _ _ H 55059 32 365 103 ltac:(vm_compute;auto))) (proj1 (PhysicalPc.get _ _ H 236793 7 849 821 ltac:(vm_compute;auto))) (proj1 (PhysicalPc.get _ _ H 236792 1 849 820 ltac:(vm_compute;auto)))).
Qed.
Definition lane2 : ArbIssue.lane := (Channel 2 (L 255982 862 1250) (L 256001 862 1269),
  ArbKill.Request (L 53441 381 35) (Tap 53218 193 (Some 145) 379 186) (Tap 53218 193 (Some 113) 379 186)
    (L 34896 383 463) (L 34897 384 188) (L 34898 381 33) (L 34899 383 462) (L 34900 384 187) (L 34901 386 173) (L 34902 388 229)).
Lemma lane2_position : nth_error ArbIssue.lanes 7 = Some lane2. Proof. reflexivity. Qed.
Lemma result2 d st : observed d st -> flag st 53443=false ->
  word st 53444 = field (word st 53218) 160 32.
Proof.
  intros H S. pose proof (ArbExec.path d st lane2
    (ArbExec.Route (ArbExec.packed 53218 379 186 146) (L 53444 381 36) (L 53443 301 176)
      ArbExec.bypass (ArbExec.packed 53218 379 186 160))
    H ltac:(vm_compute;repeat constructor;discriminate)) as Q.
  change (word st 53444 = if flag st 53443 then word st 57202 else field (word st 53218) 160 32) in Q.
  now rewrite S in Q.
Qed.
Lemma path2 d st : observed d st -> flag st 52840=true -> flag st 56756=false ->
  word st 53444=word st 55059 /\ field (word st 53218) 146 7=word st 236793 /\
  field (word st 53218) 145 1=word st 236792 /\ PhysicalGuard.read d st 53215 true.
Proof.
  intros H M N.
  destruct (ExAluArb.grant _ _ H (L 52840 296 98) (L 56756 339 154) (L 53211 343 4) (L 53213 346 53) (L 53214 348 232) (L 53215 343 5)
    ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;repeat constructor)
    ltac:(vm_compute;reflexivity) M N) as [P B].
  assert (S:flag st 53443=false) by (rewrite (ArbInteger.exact_select _ _ H);reflexivity).
  pose proof (ExAluArb.winner _ _ H 53214 2 (L 53218 379 186) _ _ _ _ ltac:(auto)
     ExMulWinner.row53216 ExMulWinner.row53217 ltac:(vm_compute;reflexivity) P) as J.
  pose proof (ExMulWinner.read_word _ _ H (L 53218 379 186) 193 _ ltac:(vm_compute;auto) J) as X.
  change (word st 53218=data st candidate2) in X.
  rewrite (result2 _ _ H S),X. destruct (projection2 _ _ H) as [D [E F0]].
  exact (conj D (conj E (conj F0 B))).
Qed.
