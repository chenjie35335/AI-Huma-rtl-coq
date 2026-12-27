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
From Huma Require Import HumaDutExMulExecute HumaDutExMulResult HumaDutStatusBits.
From Huma Require HumaMul.
Module ExMulProducer.
Import StatusBits.
Definition permitted st (l:ArbIssue.lane) :=
  flag st PhysicalGuard.running = true /\ ArbKill.keep st (snd l) = true.
Definition unique st tag l :=
  forall q, ArbProducer.eligible st tag q -> q = l.
Lemma producer st tag l y :
  In l ArbIssue.lanes -> permitted st l -> unique st tag l ->
  ArbVectors.tag st (fst l) = tag -> ArbIssue.data st l = y ->
  ArbProducer.agreeing st tag y.
Proof.
  intros I [A B] C T D. split.
  - exists l. split;[exact I|]. unfold ArbIssue.match_tag. rewrite A,B,T,Z.eqb_refl. reflexivity.
  - intros q Q. rewrite (C q Q). exact D.
Qed.
Lemma route0 st tag y :
  permitted st ExMulResult.lane0 -> unique st tag ExMulResult.lane0 ->
  field (word st 53201) 146 7 = tag -> word st 53437 = y ->
  ArbProducer.agreeing st tag y.
Proof.
  intros P U T Y. pose proof (proj1 P) as R.
  apply (producer _ _ _ _ (nth_error_In _ _ ExMulResult.lane0_position) P U).
  - unfold ArbVectors.tag,ArbVectors.fetch. rewrite R. exact T.
  - unfold ArbIssue.data,ArbVectors.data,ArbVectors.fetch. rewrite R. exact Y.
Qed.
Theorem trace0 start env snapshots j c :
  DutTrace.legal start env snapshots (S (S j)) ->
  DutTrace.signal (env j) reset_n_id 1 1 -> DutTrace.signal (env (S j)) reset_n_id 1 1 ->
  let st := fst (snapshots j) in let mid := fst (snapshots (S j)) in let after := fst (snapshots (S (S j))) in
  let tag := field (word st 16304) 158 7 in
  flag st 52775 = true -> field (word st 16304) 0 5 = 14 ->
  field (word st 16304) 114 3 = HumaMul.code c -> field (word st 16304) 117 1 = 0 ->
  word mid 236944 = 0 -> flag mid 89879 = false -> flag mid 236994 = false ->
  flag after 53563 = false -> permitted after ExMulResult.lane0 ->
  unique after tag ExMulResult.lane0 ->
  ArbIssue.issue after tag = Some (HumaMul.expected c (word st 333944) (word st 332044)).
Proof.
  intros L R R1 st mid after tag I U F W V M N A P K.
  destruct (ExMulExecute.trace0 _ _ _ _ c L R R1 I U F W V M N A) as [_ [Y T]].
  exact (ArbProducer.produced _ _ _ (route0 _ _ _ P K T Y)).
Qed.
Lemma route2 st tag y :
  permitted st ExMulResult.lane2 -> unique st tag ExMulResult.lane2 ->
  field (word st 53218) 146 7 = tag -> word st 53444 = y ->
  ArbProducer.agreeing st tag y.
Proof.
  intros P U T Y. pose proof (proj1 P) as R.
  apply (producer _ _ _ _ (nth_error_In _ _ ExMulResult.lane2_position) P U).
  - unfold ArbVectors.tag,ArbVectors.fetch. rewrite R. exact T.
  - unfold ArbIssue.data,ArbVectors.data,ArbVectors.fetch. rewrite R. exact Y.
Qed.
Theorem trace2 start env snapshots j c :
  DutTrace.legal start env snapshots (S (S j)) ->
  DutTrace.signal (env j) reset_n_id 1 1 -> DutTrace.signal (env (S j)) reset_n_id 1 1 ->
  let st := fst (snapshots j) in let mid := fst (snapshots (S j)) in let after := fst (snapshots (S (S j))) in
  let tag := field (word st 16623) 158 7 in
  flag st 52847 = true -> field (word st 16623) 0 5 = 14 ->
  field (word st 16623) 114 3 = HumaMul.code c -> field (word st 16623) 117 1 = 0 ->
  word mid 236957 = 0 -> flag mid 89879 = false -> flag mid 236994 = false ->
  flag after 53563 = false -> permitted after ExMulResult.lane2 ->
  unique after tag ExMulResult.lane2 ->
  ArbIssue.issue after tag = Some (HumaMul.expected c (word st 333694) (word st 331898)).
Proof.
  intros L R R1 st mid after tag I U F W V M N A P K.
  destruct (ExMulExecute.trace2 _ _ _ _ c L R R1 I U F W V M N A) as [_ [Y T]].
  exact (ArbProducer.produced _ _ _ (route2 _ _ _ P K T Y)).
Qed.
End ExMulProducer.
