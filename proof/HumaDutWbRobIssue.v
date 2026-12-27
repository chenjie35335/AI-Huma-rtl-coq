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
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutMatchDispatch HumaDutNpcNextExpect HumaDutNpcNextCond HumaDutCsrIrq.
From Huma Require Import HumaDutWbRobGroup.
Module WbRobIssue.
Import MatchDispatch NpcNextExpect WbRobGroup.
Section Frame.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma neq k a c x :
  different k a c -> 0<=c<32 -> PhysicalPc.holds d st (id a) 5 x ->
  B (id k) (negb (x =? c)).
Proof.
  intros T C [X E]. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold rd in E. rewrite E.
  change (value 1 (Z.land ((Z.b2z (negb ((x mod 2^5) =? (c mod 2^5))) mod 2) mod 2) 1) =
    value 1 (Z.b2z (negb (x =? c)))).
  rewrite (Z.mod_small _ _ X), (Z.mod_small c (2^5) C). destruct (x =? c); reflexivity.
Qed.
Lemma activated r q g :
  wired r q -> certified r q g -> normal st r -> B (id (lsb q)) true.
Proof.
  intros (X & Y & K & _ & _ & _ & Eq & _)
    (E4 & E5 & E6 & T1 & T2 & N18 & T3 & E19 & S & Fit & Neg & Int & F & L & Z & Sel & LD & O & Q & D)
    [Class Free].
  rewrite X in Class. rewrite F in Free.
  change (standard (word st (id (kind q)))) in Class.
  change (word st (id (eliminated g))=0) in Free.
  destruct Class as (A4 & A5 & A6 & A18 & A19).
  pose proof (PhysicalPc.get _ _ H _ _ _ _ K) as V.
  pose proof (neq _ _ _ _ E4 ltac:(lia) V) as R4.
  pose proof (neq _ _ _ _ E5 ltac:(lia) V) as R5.
  pose proof (neq _ _ _ _ E6 ltac:(lia) V) as R6.
  pose proof (NpcNextCond.equal _ _ H _ _ _ _ 5 _ 18 Eq ltac:(lia) V) as R18.
  pose proof (NpcNextCond.equal _ _ H _ _ _ _ 5 _ 19 E19 ltac:(lia) V) as R19.
  rewrite A4 in R4. rewrite A5 in R5. rewrite A6 in R6. rewrite A18 in R18. rewrite A19 in R19.
  pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ T1 R4 R5) as A.
  pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ T2 A R6) as B0.
  pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ T3 B0 (ArbKill.invert _ _ H _ _ _ _ _ N18 R18)) as C.
  pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ Fit R19 (tap_bit _ _ H _ _ _ S)) as FP.
  pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ Int C (ArbKill.invert _ _ H _ _ _ _ _ Neg FP)) as U.
  pose proof (tap_bit _ _ H _ _ _ L) as W. unfold flag in W. rewrite Free in W.
  pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ Sel U (ArbKill.invert _ _ H _ _ _ _ _ Z W)) as J.
  pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ O J (tap_bit _ _ H _ _ _ LD)) as P.
  assert (First:B (id (first g)) true).
  { apply (compute _ _ H _ _ _ _ _ _ Q).
    unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr].
    change (B (id (with_load g)) true) in P. unfold PhysicalGuard.read in P. rewrite P. reflexivity. }
  apply (compute _ _ H _ _ _ _ _ _ D).
  unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr].
  unfold PhysicalGuard.read in First. rewrite First. reflexivity.
Qed.
End Frame.
End WbRobIssue.
