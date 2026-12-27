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
 HumaDutExAluRows3 HumaDutExAluUnit3 HumaDutExAluPath3.
Module ExAluTrace3.
Import StatusBits ExAluGpr ExMulProducer ExMulRetire.
Lemma producer3 d st c : observed d st -> Bus.routed d st ->
  flag st 52877=true -> flag st 56890=false -> word st 236850=1 ->
  flag st 53563=false -> flag st PhysicalGuard.running=true ->
  ExAluCore.controls st tree3 u3 c -> unique st (word st 236851) lane3 ->
  ArbProducer.agreeing st (word st 236851) (ExAlu.result c (word st 236871) (word st 236873)).
Proof.
  intros H I M N W F R C U.
  destruct (path3 _ _ H M N ) as (A & T & D & B).
  rewrite (output3 _ _ c H I C) in A. rewrite W in D.
  assert (P:flag st 53445=true).
  { exact (ExMulPermit.valid_word _ _ H (L 53445 381 170) (L 53223 322 703) (L 53226 379 187)
      ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;reflexivity) B D). }
  destruct (ExMulPermit.no_flush _ _ H F) as [J Q].
  assert (K:permitted st lane3).
  { split;[exact R|]. unfold ArbKill.keep.
    change (negb (flag st 89879) && flag st 53445 && (field (word st 53226) 145 1 =? 1)
      && negb (flag st 236994 && negb (Z.land (field (word st 53226) 113 32) (word st 165934) =? 0)) = true).
    rewrite J,Q,P,D. reflexivity. }
  apply (producer _ _ _ _ (nth_error_In _ _ lane3_position) K U).
  - unfold ArbVectors.tag,ArbVectors.fetch. rewrite R. exact T.
  - unfold ArbIssue.data,ArbVectors.data,ArbVectors.fetch. rewrite R. exact A.
Qed.
Theorem trace3 start env snapshots j k c n :
  DutTrace.legal start env snapshots (S k) ->
  let st := fst (snapshots j) in let wb:=fst (snapshots (S j)) in
  let commit := fst (snapshots (S k)) in let i := Slots.slot (env (S k)) in
  flag st 52877=true -> flag st 56890=false -> word st 236850=1 ->
  flag st 53563=false -> flag st PhysicalGuard.running=true -> flag wb PhysicalGuard.running=true ->
  ExAluCore.controls st tree3 u3 c -> unique st (word st 236851) lane3 ->
  retained env snapshots (S j) k (word st 236851) ->
  ExAlu.encoding (FetchLine.instruction (fst (snapshots k)) i) c ->
  operands commit (word st 236871) (word st 236873) -> (69<=n<=70)%nat -> PhysicalEvent.passes commit n.
Proof.
  intros L st wb commit i M N W F R A C U T E O Z.
  pose proof (proj1 T) as B.
  destruct (ExAluGpr.inputs _ _ _ _ (earlier _ _ _ _ j L ltac:(lia))) as [d H].
  pose proof (producer3 _ _ c (proj1 H) (proj2 H) M N W F R C U) as P.
  exact (ExAluGpr.compare _ _ _ _ _ _ c _ _ _ L T A P E O Z).
Qed.
End ExAluTrace3.
