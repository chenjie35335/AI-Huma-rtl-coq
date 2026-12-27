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
From Huma Require Import HumaDutRobDonePort HumaDutMatchDispatch HumaDutMatchMux HumaDutMatchRoutes HumaDutMatchPath.
From Huma Require Import HumaDutStq HumaDutRobDoneBank HumaDutRobDoneBankMap HumaDutCsrIrq
 HumaDutRobDoneEnqueue HumaDutRobDoneAllocation HumaDutRobDoneDispatch.
Module WbRobIngress.
Import RobBank RobBankMap.
Lemma stage d st b n : observed d st -> (b<8)%nat -> (n<8)%nat ->
  flag st (Stq.id (select (link b n))) = RobBank.hit st b n.
Proof.
  intros H J N.
  pose proof (RobPort.each_apply _ _ (proj1 (proj1 (andb_true_iff _ _)
    (RobPort.each_apply _ _ RobBankMap.checked b J))) n N) as R.
  unfold audit in R. cbv zeta in R. rewrite !andb_true_iff in R.
  destruct R as [[[A D] W] L].
  destruct (addr d st H n N) as [U V].
  pose proof (equal d st H _ _ _ _ _ A U ltac:(lia)) as C.
  exact (ReadRoute.bit_value _ _ _ _ (CsrIrq.land _ _ H _ _ _ _ _ _ _
      (certified _ _ _ D) (pulse_value d st H n N) C)).
Qed.
Definition lane n := nth n MatchDispatch.dispatch MatchDispatch.lane0.
Definition ports bs := map (fun b => (ReadZero.id (MatchMux.cond b),MatchMux.src_lane b)) bs.
Fixpoint plan b n := match n with
  | O => []
  | S i => (Stq.id (select (link b i)),lane i)::plan b i end.
Fixpoint decide st (xs:list (Z*MatchDispatch.lane)) :=
  match xs with [] => None | (k,r)::tail => if flag st k then Some r else decide st tail end.
Lemma wiring b : (b<8)%nat ->
  ports (nth b MatchRoutes.banks []) = plan b 8.
Proof. do 8 (destruct b;[intro;reflexivity|]). lia. Qed.
Lemma mux_out st bs : MatchMux.chosen st bs = decide st (ports bs).
Proof.
  induction bs as [|x xs IH]; [reflexivity|].
  unfold ports in *. cbn [MatchMux.chosen map decide]. now rewrite IH.
Qed.
Lemma hit_choice d st b n : observed d st -> (b<8)%nat -> (n<=8)%nat ->
  decide st (plan b n) = option_map lane (RobBank.choice st b n).
Proof.
  intros H B N. induction n as [|n IH];[reflexivity|].
  cbn [decide plan RobBank.choice]. rewrite (stage d st b n H B ltac:(lia)).
  destruct (RobBank.hit st b n);[reflexivity|apply IH;lia].
Qed.
Lemma chosen d st n : observed d st ->
  MatchMux.chosen st (MatchPath.route n) = option_map lane (RobBank.choice st (n mod 8) 8).
Proof.
  intro H. assert (B:(n mod 8 < 8)%nat) by (apply Nat.mod_upper_bound;lia).
  unfold MatchPath.route. rewrite mux_out, (wiring _ B).
  exact (hit_choice _ _ _ 8 H B ltac:(lia)).
Qed.
End WbRobIngress.
