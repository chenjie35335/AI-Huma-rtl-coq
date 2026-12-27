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
From Huma Require Import HumaDutExAluCore HumaDutExAluRows2.
Definition u2 := ExAluLogic.Unit (L 326307 160 222)
  (ExAluLogic.Port (L 236812 849 840) (L 236808 849 836) (L 236813 849 841) (L 54716 7 644))
  (ExAluLogic.Port (L 236814 849 842) (L 236803 849 831) (L 236815 849 843) (L 54717 7 672))
  (L 54735 162 237) (L 54736 163 358) (L 54738 189 157) (L 54739 190 769)
  (ExAluLogic.Side (L 54740 193 185) (L 54741 195 204)) (ExAluLogic.Side (L 54742 193 186) (L 54743 195 205)) (ExAluLogic.Side (L 54745 193 187) (L 54746 195 206))
  (L 54744 196 611) (L 54747 197 315).
Definition adder2 := ExAluAdd.Adder (L 326273 161 309) (L 380301 7 1955) (L 326275 162 246) (L 326276 163 362) (L 54719 189 161) (L 54720 190 772) (L 54722 190 773) (L 54723 193 190).
Lemma circuit2 : ExAluCore.wired tree2 u2 adder2.
Proof.
  split;[exact wired2|]. split;[vm_compute;repeat constructor;discriminate|].
  split;[vm_compute;repeat constructor;discriminate|]. split;reflexivity.
Qed.
Lemma output2 d st c : observed d st -> Bus.routed d st -> ExAluCore.controls st tree2 u2 c ->
  word st 55059 = ExAlu.result c (word st 236813) (word st 236815).
Proof. intros H I C. exact (ExAluCore.run _ _ _ _ _ _ H I circuit2 C). Qed.
