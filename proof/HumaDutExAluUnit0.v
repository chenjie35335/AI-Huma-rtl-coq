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
From Huma Require Import HumaDutExAluCore HumaDutExAluRows0.
Definition u0 := ExAluLogic.Unit (L 327211 160 218)
  (ExAluLogic.Port (L 236580 849 608) (L 236576 849 604) (L 236581 849 609) (L 53734 7 566))
  (ExAluLogic.Port (L 236582 849 610) (L 236571 849 599) (L 236583 849 611) (L 53735 7 594))
  (L 53754 162 215) (L 53755 163 346) (L 53756 189 143) (L 53757 190 691)
  (ExAluLogic.Side (L 53758 193 169) (L 53759 195 168)) (ExAluLogic.Side (L 53760 193 170) (L 53761 195 169)) (ExAluLogic.Side (L 53763 193 171) (L 53764 195 170))
  (L 53762 196 533) (L 53765 197 301).
Definition adder0 := ExAluAdd.Adder (L 327197 161 281) (L 380569 7 2223) (L 327198 162 224) (L 327199 163 350) (L 53737 189 147) (L 53738 190 694) (L 53739 190 695) (L 53740 193 174).
Lemma circuit0 : ExAluCore.wired tree0 u0 adder0.
Proof.
  split;[exact wired0|]. split;[vm_compute;repeat constructor;discriminate|].
  split;[vm_compute;repeat constructor;discriminate|]. split;reflexivity.
Qed.
Lemma output0 d st c : observed d st -> Bus.routed d st -> ExAluCore.controls st tree0 u0 c ->
  word st 54070 = ExAlu.result c (word st 236581) (word st 236583).
Proof. intros H I C. exact (ExAluCore.run _ _ _ _ _ _ H I circuit0 C). Qed.
