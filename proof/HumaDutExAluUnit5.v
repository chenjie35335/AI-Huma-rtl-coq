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
From Huma Require Import HumaDutExAluCore HumaDutExAluRows5.
Definition u5 := ExAluLogic.Unit (L 325058 160 228)
  (ExAluLogic.Port (L 236290 849 318) (L 236286 849 314) (L 236291 849 319) (L 56190 7 746))
  (ExAluLogic.Port (L 236292 849 320) (L 236281 849 309) (L 236293 849 321) (L 56191 7 774))
  (L 56209 162 270) (L 56210 163 376) (L 56211 190 6) (L 56212 190 886)
  (ExAluLogic.Side (L 56213 193 209) (L 56214 195 258)) (ExAluLogic.Side (L 56215 193 210) (L 56216 195 259)) (ExAluLogic.Side (L 56218 193 211) (L 56219 195 260))
  (L 56217 196 728) (L 56220 198 2).
Definition adder5 := ExAluAdd.Adder (L 325044 161 351) (L 379984 7 1638) (L 325045 162 279) (L 325046 163 380) (L 56193 190 10) (L 56194 190 889) (L 56195 190 890) (L 56196 193 214).
Lemma circuit5 : ExAluCore.wired tree5 u5 adder5.
Proof.
  split;[exact wired5|]. split;[vm_compute;repeat constructor;discriminate|].
  split;[vm_compute;repeat constructor;discriminate|]. split;reflexivity.
Qed.
Lemma output5 d st c : observed d st -> Bus.routed d st -> ExAluCore.controls st tree5 u5 c ->
  word st 56526 = ExAlu.result c (word st 236291) (word st 236293).
Proof. intros H I C. exact (ExAluCore.run _ _ _ _ _ _ H I circuit5 C). Qed.
