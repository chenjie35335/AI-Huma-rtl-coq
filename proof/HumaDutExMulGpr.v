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
From Huma Require Import HumaDutExMulWrite HumaDutExMulResult HumaDutExMulProducer HumaDutExMulRetire
  HumaDutExMulLookup HumaDutStatusBits HumaDutArbHistory HumaDutGprData HumaDutFetchLine HumaDutCsrEvent.
From Huma Require HumaMul.
Module ExMulGpr.
Import StatusBits ExMulRetire.
(* Bind the two issue operands to the selected register reads in the
   integrated reference model. No result comparison is assumed. *)
Definition operands st x y := word st 215200 = x /\ word st 215215 = y.
Theorem compare start env snapshots j k tag c x y n :
  DutTrace.legal start env snapshots (S k) ->
  let commit := fst (snapshots (S k)) in
  let i := Slots.slot (env (S k)) in
  retained env snapshots j k tag ->
  Arb.write (fst (snapshots j)) tag = Some (HumaMul.expected c x y) ->
  ExMulLookup.encoding (FetchLine.instruction (fst (snapshots k)) i) c ->
  operands commit x y -> (69<=n<=70)%nat -> PhysicalEvent.passes commit n.
Proof.
  intros L commit i (B & N & T & Q) W F [X Y] R.
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  apply (GprData.on_trace _ _ _ _ n L R). intro E.
  unfold GprData.needs. fold i commit. intros _ z U.
  rewrite (ExMulLookup.write d commit _ c _ H F),X,Y in U.
  injection U as <-. unfold ArbHistory.produces.
  fold i in T. rewrite T,(proj2 (Z.eqb_neq _ _) N).
  exists j. split;[exact B|]. split.
  - rewrite <- (ArbHistory.observed_event _ _ _ _ _ (earlier _ _ _ _ j L ltac:(lia)) N). exact W.
  - intros m Z. rewrite <- (ArbHistory.observed_event _ _ _ _ _ (earlier _ _ _ _ m L ltac:(lia)) N).
    exact (Q m Z).
Qed.
Theorem trace0 start env snapshots j k c n :
  DutTrace.legal start env snapshots (S k) ->
  DutTrace.signal (env j) reset_n_id 1 1 -> DutTrace.signal (env (S j)) reset_n_id 1 1 ->
  let st := fst (snapshots j) in let mid := fst (snapshots (S j)) in let after := fst (snapshots (S (S j))) in
  let wb := fst (snapshots (S (S (S j)))) in let tag := field (word st 16304) 158 7 in
  let i := Slots.slot (env (S k)) in let commit := fst (snapshots (S k)) in
  flag st 52775 = true -> field (word st 16304) 0 5 = 14 ->
  field (word st 16304) 114 3 = HumaMul.code c -> field (word st 16304) 117 1 = 0 ->
  field (word st 16304) 126 1 = 1 ->
  word mid 236944 = 0 -> flag mid 53563 = false -> flag after 53563 = false ->
  flag after PhysicalGuard.running = true -> flag wb PhysicalGuard.running = true ->
  ExMulProducer.unique after tag ExMulResult.lane0 ->
  retained env snapshots (S (S (S j))) k tag ->
  ExMulLookup.encoding (FetchLine.instruction (fst (snapshots k)) i) c ->
  operands commit (word st 333944) (word st 332044) ->
  (69<=n<=70)%nat -> PhysicalEvent.passes commit n.
Proof.
  intros L R R1 st mid after wb tag i commit I U F W D V M N A Y Z T E O P.
  pose proof (proj1 T) as B. pose proof (proj1 (proj2 T)) as NZ.
  pose proof (ExMulWrite.trace0 _ _ _ j c (earlier _ _ _ _ (S (S (S j))) L ltac:(lia)) R R1 I U F W D NZ V M N A Y Z) as G.
  exact (compare _ _ _ _ _ _ c _ _ _ L T G E O P).
Qed.
Theorem trace2 start env snapshots j k c n :
  DutTrace.legal start env snapshots (S k) ->
  DutTrace.signal (env j) reset_n_id 1 1 -> DutTrace.signal (env (S j)) reset_n_id 1 1 ->
  let st := fst (snapshots j) in let mid := fst (snapshots (S j)) in let after := fst (snapshots (S (S j))) in
  let wb := fst (snapshots (S (S (S j)))) in let tag := field (word st 16623) 158 7 in
  let i := Slots.slot (env (S k)) in let commit := fst (snapshots (S k)) in
  flag st 52847 = true -> field (word st 16623) 0 5 = 14 ->
  field (word st 16623) 114 3 = HumaMul.code c -> field (word st 16623) 117 1 = 0 ->
  field (word st 16623) 126 1 = 1 ->
  word mid 236957 = 0 -> flag mid 53563 = false -> flag after 53563 = false ->
  flag after PhysicalGuard.running = true -> flag wb PhysicalGuard.running = true ->
  ExMulProducer.unique after tag ExMulResult.lane2 ->
  retained env snapshots (S (S (S j))) k tag ->
  ExMulLookup.encoding (FetchLine.instruction (fst (snapshots k)) i) c ->
  operands commit (word st 333694) (word st 331898) ->
  (69<=n<=70)%nat -> PhysicalEvent.passes commit n.
Proof.
  intros L R R1 st mid after wb tag i commit I U F W D V M N A Y Z T E O P.
  pose proof (proj1 T) as B. pose proof (proj1 (proj2 T)) as NZ.
  pose proof (ExMulWrite.trace2 _ _ _ j c (earlier _ _ _ _ (S (S (S j))) L ltac:(lia)) R R1 I U F W D NZ V M N A Y Z) as G.
  exact (compare _ _ _ _ _ _ c _ _ _ L T G E O P).
Qed.
End ExMulGpr.
