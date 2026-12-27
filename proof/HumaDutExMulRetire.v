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
From Huma Require Import HumaDutExMulWrite HumaDutExMulResult HumaDutExMulProducer
  HumaDutStatusBits HumaDutArbHistory HumaDutGprData.
From Huma Require HumaMul.
Module ExMulRetire.
Import StatusBits.
Lemma earlier start env snapshots n m :
  DutTrace.legal start env snapshots n -> (m<=n)%nat -> DutTrace.legal start env snapshots m.
Proof.
  intros L B. induction B;[exact L|]. apply IHB. exact (DutEdge.previous _ _ _ _ L).
Qed.
Definition retained env (snapshots:nat->IFF) j k tag :=
  (j<=k)%nat /\ tag<>0 /\ Prf.preg (fst (snapshots k)) (Slots.slot (env (S k))) = tag /\
  forall n, (j<n<=k)%nat -> Arb.write (fst (snapshots n)) tag = None.
Lemma readback start env snapshots j k tag y :
  DutTrace.legal start env snapshots (S k) -> DutTrace.signal (env k) reset_n_id 1 1 ->
  retained env snapshots j k tag -> Arb.write (fst (snapshots j)) tag = Some y ->
  DutTrace.signal (fst (snapshots (S k))) 104791 32 y.
Proof.
  intros L R (B & N & T & Q) W. apply (GprData.data_pin _ _ _ _ _ _ L R eq_refl).
  unfold ArbHistory.produces. rewrite T,(proj2 (Z.eqb_neq _ _) N).
  exists j. split;[exact B|]. split.
  - rewrite <- (ArbHistory.observed_event _ _ _ _ _ (earlier _ _ _ _ j L ltac:(lia)) N). exact W.
  - intros n X. rewrite <- (ArbHistory.observed_event _ _ _ _ _ (earlier _ _ _ _ n L ltac:(lia)) N).
    exact (Q n X).
Qed.
Theorem trace0 start env snapshots j k c :
  DutTrace.legal start env snapshots (S k) ->
  DutTrace.signal (env j) reset_n_id 1 1 -> DutTrace.signal (env (S j)) reset_n_id 1 1 ->
  DutTrace.signal (env k) reset_n_id 1 1 ->
  let st := fst (snapshots j) in let mid := fst (snapshots (S j)) in let after := fst (snapshots (S (S j))) in
  let wb := fst (snapshots (S (S (S j)))) in let tag := field (word st 16304) 158 7 in
  flag st 52775 = true -> field (word st 16304) 0 5 = 14 ->
  field (word st 16304) 114 3 = HumaMul.code c -> field (word st 16304) 117 1 = 0 ->
  field (word st 16304) 126 1 = 1 ->
  word mid 236944 = 0 -> flag mid 53563 = false -> flag after 53563 = false ->
  flag after PhysicalGuard.running = true -> flag wb PhysicalGuard.running = true ->
  ExMulProducer.unique after tag ExMulResult.lane0 ->
  retained env snapshots (S (S (S j))) k tag ->
  DutTrace.signal (fst (snapshots (S k))) 104791 32 (HumaMul.expected c (word st 333944) (word st 332044)).
Proof.
  intros L R R1 Rk st mid after wb tag I U F W D V M N A Y Z T.
  pose proof (proj1 T) as B. pose proof (proj1 (proj2 T)) as NZ.
  apply (readback _ _ _ _ _ _ _ L Rk T).
  exact (ExMulWrite.trace0 _ _ _ j c (earlier _ _ _ _ (S (S (S j))) L ltac:(lia)) R R1 I U F W D NZ V M N A Y Z).
Qed.
Theorem trace2 start env snapshots j k c :
  DutTrace.legal start env snapshots (S k) ->
  DutTrace.signal (env j) reset_n_id 1 1 -> DutTrace.signal (env (S j)) reset_n_id 1 1 ->
  DutTrace.signal (env k) reset_n_id 1 1 ->
  let st := fst (snapshots j) in let mid := fst (snapshots (S j)) in let after := fst (snapshots (S (S j))) in
  let wb := fst (snapshots (S (S (S j)))) in let tag := field (word st 16623) 158 7 in
  flag st 52847 = true -> field (word st 16623) 0 5 = 14 ->
  field (word st 16623) 114 3 = HumaMul.code c -> field (word st 16623) 117 1 = 0 ->
  field (word st 16623) 126 1 = 1 ->
  word mid 236957 = 0 -> flag mid 53563 = false -> flag after 53563 = false ->
  flag after PhysicalGuard.running = true -> flag wb PhysicalGuard.running = true ->
  ExMulProducer.unique after tag ExMulResult.lane2 ->
  retained env snapshots (S (S (S j))) k tag ->
  DutTrace.signal (fst (snapshots (S k))) 104791 32 (HumaMul.expected c (word st 333694) (word st 331898)).
Proof.
  intros L R R1 Rk st mid after wb tag I U F W D V M N A Y Z T.
  pose proof (proj1 T) as B. pose proof (proj1 (proj2 T)) as NZ.
  apply (readback _ _ _ _ _ _ _ L Rk T).
  exact (ExMulWrite.trace2 _ _ _ j c (earlier _ _ _ _ (S (S (S j))) L ltac:(lia)) R R1 I U F W D NZ V M N A Y Z).
Qed.
End ExMulRetire.
