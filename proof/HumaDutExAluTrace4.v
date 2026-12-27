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
From Huma Require Import HumaDutExAlu HumaDutExMulProducer HumaDutExMulRetire
 HumaDutStatusBits HumaDutArbHistory HumaDutGprData HumaDutFetchLine HumaDutCsrEvent.
From Huma Require Import HumaDutExAluGpr HumaDutExAluCore HumaDutExMulPermit
 HumaDutExAluRows4 HumaDutExAluUnit4 HumaDutExAluPath4.
Module ExAluTrace4.
Import StatusBits ExAluGpr ExMulProducer ExMulRetire.
Lemma producer4 d st c : observed d st -> Bus.routed d st ->
  flag st 52898=true -> word st 236879=1 ->
  flag st 53563=false -> flag st PhysicalGuard.running=true ->
  ExAluCore.controls st tree4 u4 c -> unique st (word st 236880) lane4 ->
  ArbProducer.agreeing st (word st 236880) (ExAlu.result c (word st 236900) (word st 236902)).
Proof.
  intros H I M W F R C U.
  destruct (path4 _ _ H M ) as (A & T & D).
  rewrite (output4 _ _ c H I C) in A. rewrite W in D.
  pose proof (tap_bit _ _ H 52898 296 101 ltac:(vm_compute;auto)) as B.
  rewrite M in B.
  assert (P:flag st 53448=true).
  { exact (ExMulPermit.valid_word _ _ H (L 53448 379 191) (L 52898 296 101) (L 53232 378 5)
      ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;reflexivity) B D). }
  destruct (ExMulPermit.no_flush _ _ H F) as [J Q].
  assert (K:permitted st lane4).
  { split;[exact R|]. unfold ArbKill.keep.
    change (negb (flag st 89879) && flag st 53448 && (field (word st 53232) 145 1 =? 1)
      && negb (flag st 236994 && negb (Z.land (field (word st 53232) 113 32) (word st 165934) =? 0)) = true).
    rewrite J,Q,P,D. reflexivity. }
  apply (producer _ _ _ _ (nth_error_In _ _ lane4_position) K U).
  - unfold ArbVectors.tag,ArbVectors.fetch. rewrite R. exact T.
  - unfold ArbIssue.data,ArbVectors.data,ArbVectors.fetch. rewrite R. exact A.
Qed.
Theorem trace4 start env snapshots j k c n :
  DutTrace.legal start env snapshots (S k) ->
  let st := fst (snapshots j) in let wb:=fst (snapshots (S j)) in
  let commit := fst (snapshots (S k)) in let i := Slots.slot (env (S k)) in
  flag st 52898=true -> word st 236879=1 ->
  flag st 53563=false -> flag st PhysicalGuard.running=true -> flag wb PhysicalGuard.running=true ->
  ExAluCore.controls st tree4 u4 c -> unique st (word st 236880) lane4 ->
  retained env snapshots (S j) k (word st 236880) ->
  ExAlu.encoding (FetchLine.instruction (fst (snapshots k)) i) c ->
  operands commit (word st 236900) (word st 236902) -> (69<=n<=70)%nat -> PhysicalEvent.passes commit n.
Proof.
  intros L st wb commit i M W F R A C U T E O Z.
  pose proof (proj1 T) as B.
  destruct (ExAluGpr.inputs _ _ _ _ (earlier _ _ _ _ j L ltac:(lia))) as [d H].
  pose proof (producer4 _ _ c (proj1 H) (proj2 H) M W F R C U) as P.
  exact (ExAluGpr.compare _ _ _ _ _ _ c _ _ _ L T A P E O Z).
Qed.
End ExAluTrace4.
