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
From Huma Require Import HumaDutWbRobIssue.
Module WbRobClass.
Import MatchDispatch NpcNextExpect WbRobGroup.
Lemma mask d st r q : observed d st -> wired r q ->
  PhysicalGuard.read d st (id (lsb q)) true ->
  Z.testbit (pick st 3 (f18 r)) 0 = true.
Proof.
  intros H (_&Y&_&_&_&_&_&_&_&D&U&_&C&_&F&G&M) O.
  rewrite Y.
  pose proof (tap_bit _ _ H _ _ _ D) as T.
  pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ U)) as Q.
  pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ C)) as S.
  set (x:=flag st (id (set1 q))) in *.
  set (s:=flag st (id (store q))) in *.
  set (a:=flag st (id (sc q))) in *.
  assert (I:rd d st (id (partial q)) = value 3 (if x then 3 else 1)).
  { apply (Frame.compute _ _ H _ _ _ _ _ _ F).
    unfold ev,ReadZero.op,join,node,RV.resize,RV.cast. cbn [evalExpr].
    unfold PhysicalGuard.read in Q,O. rewrite Q,O. destruct x;reflexivity. }
  assert (N:rd d st (id (high q)) = value 3 (if s then if x then 7 else 5 else if x then 3 else 1)).
  { apply (Frame.compute _ _ H _ _ _ _ _ _ G).
    unfold ev,ReadZero.op,low2,tap_expr,ReadZero.t,join,node,RV.resize,RV.cast. cbn [evalExpr offset key].
    unfold PhysicalGuard.read in T. unfold rd in I. rewrite T,I. destruct x,s;reflexivity. }
  assert (Z1:rd d st (id (result q)) = value 3 (if a then 5 else if s then if x then 7 else 5 else if x then 3 else 1)).
  { apply (Frame.compute _ _ H _ _ _ _ _ _ M).
    unfold ev,ReadZero.op,node,RV.resize,RV.cast. cbn [evalExpr].
    unfold PhysicalGuard.read in S. unfold rd in N. rewrite S,N. destruct x,s,a;reflexivity. }
  rewrite (proj1 (typed d st H _ _ _ _ (width_of _ _ _ M))) in Z1.
  change (Z.testbit (word st (id (result q))) 0 = true).
  unfold word. rewrite Z1. destruct x,s,a;reflexivity.
Qed.
Lemma paired r : In r dispatch -> exists q g, wired r q /\ certified r q g.
Proof.
  intro I. revert I. generalize WbRobGroup.checked NpcNextExpect.checked.
  generalize stages routes dispatch. intros xs ys zs A B. revert xs A.
  induction B;[contradiction|]. intros [|g gs] P [<-|I]; inversion P;subst.
  - exists y,g. auto.
  - eapply IHB;eauto.
Qed.
Lemma expect d st r : observed d st -> In r dispatch -> normal st r ->
  Z.testbit (pick st 3 (f18 r)) 0 = true.
Proof.
  intros H I A. destruct (paired _ I) as (q & g & W & T).
  exact (mask _ _ _ _ H W (WbRobIssue.activated _ _ H _ _ _ W T A)).
Qed.
End WbRobClass.
