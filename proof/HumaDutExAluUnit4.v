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
From Huma Require Import HumaDutExAluCore HumaDutExAluRows4.
Definition u4 := ExAluLogic.Unit (L 325391 160 226)
  (ExAluLogic.Port (L 236899 849 927) (L 236895 849 923) (L 236900 849 928) (L 55700 7 715))
  (ExAluLogic.Port (L 236901 849 929) (L 236890 849 918) (L 236902 849 930) (L 55701 7 743))
  (L 55719 162 259) (L 55720 163 370) (L 55721 189 171) (L 55722 190 847)
  (ExAluLogic.Side (L 55723 193 201) (L 55724 195 240)) (ExAluLogic.Side (L 55726 193 202) (L 55727 195 241)) (ExAluLogic.Side (L 55729 193 203) (L 55730 195 242))
  (L 55728 196 689) (L 55731 197 329).
Definition adder4 := ExAluAdd.Adder (L 325383 161 337) (L 380071 7 1725) (L 325384 162 268) (L 325385 163 374) (L 55704 190 3) (L 55705 190 850) (L 55706 190 851) (L 55707 193 206).
Lemma circuit4 : ExAluCore.wired tree4 u4 adder4.
Proof.
  split;[exact wired4|]. split;[vm_compute;repeat constructor;discriminate|].
  split;[vm_compute;repeat constructor;discriminate|]. split;reflexivity.
Qed.
Lemma output4 d st c : observed d st -> Bus.routed d st -> ExAluCore.controls st tree4 u4 c ->
  word st 56035 = ExAlu.result c (word st 236900) (word st 236902).
Proof. intros H I C. exact (ExAluCore.run _ _ _ _ _ _ H I circuit4 C). Qed.
