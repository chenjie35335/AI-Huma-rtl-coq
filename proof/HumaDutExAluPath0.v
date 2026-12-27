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
Definition candidate0 := fmt (pin 52753 296 93 1)
  (pin 54070 365 101 32)
  (pin 236561 849 589 7)
  (pin 236560 849 588 1)
  (pin 52754 23 729 32)
  (Cat (pin 236575 849 603 5) (pin 236578 849 606 7))
  (Cat (Cat (pin 236577 849 605 1) (Lit 34 0)) (Cat (pin 236558 849 586 5) (pin 236565 849 593 6)))
  (Cat (Cat (Cat (pin 236576 849 604 32) (pin 236566 849 594 1)) (Cat (pin 236569 849 597 3) (sub 236570 849 598 7 2 5))) (Cat (Cat (pin 236572 849 600 1) (pin 236585 849 613 6)) (Cat (pin 236584 849 612 1) (pin 236574 849 602 6)))).
Lemma projection0 d st (H:observed d st) :
  fields (data st candidate0) (word st 54070) (word st 236561) (word st 236560).
Proof.
  exact (split_fields st (pin 52753 296 93 1) (pin 54070 365 101 32) (pin 236561 849 589 7) (pin 236560 849 588 1) (pin 52754 23 729 32) (Cat (pin 236575 849 603 5) (pin 236578 849 606 7)) (Cat (Cat (pin 236577 849 605 1) (Lit 34 0)) (Cat (pin 236558 849 586 5) (pin 236565 849 593 6))) (Cat (Cat (Cat (pin 236576 849 604 32) (pin 236566 849 594 1)) (Cat (pin 236569 849 597 3) (sub 236570 849 598 7 2 5))) (Cat (Cat (pin 236572 849 600 1) (pin 236585 849 613 6)) (Cat (pin 236584 849 612 1) (pin 236574 849 602 6))))
    eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
    (proj1 (PhysicalPc.get _ _ H 54070 32 365 101 ltac:(vm_compute;auto))) (proj1 (PhysicalPc.get _ _ H 236561 7 849 589 ltac:(vm_compute;auto))) (proj1 (PhysicalPc.get _ _ H 236560 1 849 588 ltac:(vm_compute;auto)))).
Qed.
Definition lane0 : ArbIssue.lane := (Channel 0 (L 255972 862 1240) (L 255991 862 1259),
  ArbKill.Request (L 53434 382 260) (Tap 53201 193 (Some 145) 380 774) (Tap 53201 193 (Some 113) 380 774)
    (L 34880 383 1026) (L 34881 385 177) (L 34882 382 258) (L 34883 383 1025) (L 34884 385 176) (L 34885 387 501) (L 34886 390 40)).
Lemma lane0_position : nth_error ArbIssue.lanes 9 = Some lane0. Proof. reflexivity. Qed.
Lemma result0 d st : observed d st -> flag st 53436=false ->
  word st 53437 = field (word st 53201) 160 32.
Proof.
  intros H S. pose proof (ArbExec.path d st lane0
    (ArbExec.Route (ArbExec.packed 53201 380 774 146) (L 53437 382 261) (L 53436 355 257)
      ArbExec.bypass (ArbExec.packed 53201 380 774 160))
    H ltac:(vm_compute;repeat constructor;discriminate)) as Q.
  change (word st 53437 = if flag st 53436 then word st 57202 else field (word st 53201) 160 32) in Q.
  now rewrite S in Q.
Qed.
Lemma path0 d st : observed d st -> flag st 52753=true -> flag st 56672=false ->
  word st 53437=word st 54070 /\ field (word st 53201) 146 7=word st 236561 /\
  field (word st 53201) 145 1=word st 236560 /\ PhysicalGuard.read d st 53196 true.
Proof.
  intros H M N.
  destruct (ExAluArb.grant0 _ _ H M N) as (P & B & S).
  pose proof (ExAluArb.winner _ _ H 53194 3 (L 53199 379 184) _ _ _ _ ltac:(auto)
     ExMulWinner.row53197 ExMulWinner.row53198 ltac:(vm_compute;reflexivity) P) as J.
  assert (F:ev d st (ExMulMask.gate 53194 2)=value 1 0).
  { unfold ev,ExMulMask.gate,node. cbn [evalExpr]. unfold rd in P. rewrite P. reflexivity. }
  pose proof (ExMulMask.masked _ _ H 193 _ _ _ _ false ltac:(lia) (expand193 d st) ExMulWinner.row53200 F) as Q.
  pose proof (merge _ _ H 193 (L 53201 380 774) (L 53199 379 184) (L 53200 352 179)
    _ ltac:(lia) ltac:(vm_compute;reflexivity) J Q) as R.
  pose proof (ExMulWinner.read_word _ _ H (L 53201 380 774) 193 _ ltac:(vm_compute;auto) R) as X.
  change (word st 53201=data st candidate0) in X.
  rewrite (result0 _ _ H S),X. destruct (projection0 _ _ H) as [D [E F0]].
  exact (conj D (conj E (conj F0 B))).
Qed.
