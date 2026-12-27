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
From Huma Require Import HumaDutExAlu HumaDutExAluLogic HumaDutExAluTree HumaDutExAluAdd HumaDutExMulMask.
Module ExAluCore.
Import ExAlu ExAluLogic.
Definition wired m u r :=
  ExAluTree.wired m /\ ExAluLogic.wired u /\ ExAluAdd.wired u r /\
  ExAluTree.packet_in (ExAluTree.adder m) = ExMulMask.Pin 32 (ExAluTree.plain (ExAluAdd.answer r) 32) /\
  ExAluTree.packet_in (ExAluTree.logical_arm m) = ExMulMask.Pin 32 (ExAluTree.plain (final u) 32).
Definition controls st m u c :=
  ExAluTree.selected st m (arithmetic c) /\
  if arithmetic c then ExAluAdd.selected st u c else ExAluLogic.selected st u c.
Lemma run d st m u r c :
  observed d st -> Bus.routed d st -> wired m u r -> controls st m u c ->
  word st (id (ExAluTree.bus m)) = result c (val st (pa u)) (val st (pb u)).
Proof.
  intros H I (M & U & R & A & B) [T P].
  rewrite (ExAluTree.run _ _ H _ _ M T). destruct (arithmetic c) eqn:E.
  - rewrite A. exact (ExAluAdd.run _ _ H _ _ _ I U R P E).
  - rewrite B. exact (ExAluLogic.run _ _ H _ _ U P E).
Qed.
End ExAluCore.
