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
From Huma Require Import HumaDutExAluCore HumaDutExAluRows3.
Definition u3 := ExAluLogic.Unit (L 325841 160 224)
  (ExAluLogic.Port (L 236870 849 898) (L 236866 849 894) (L 236871 849 899) (L 55212 7 684))
  (ExAluLogic.Port (L 236872 849 900) (L 236861 849 889) (L 236873 849 901) (L 55213 7 712))
  (L 55231 162 248) (L 55232 163 364) (L 55233 189 164) (L 55234 190 808)
  (ExAluLogic.Side (L 55235 193 193) (L 55236 195 222)) (ExAluLogic.Side (L 55237 193 194) (L 55238 195 223)) (ExAluLogic.Side (L 55240 193 195) (L 55241 195 224))
  (L 55239 196 650) (L 55242 197 322).
Definition adder3 := ExAluAdd.Adder (L 325791 161 323) (L 380161 7 1815) (L 325792 162 257) (L 325794 163 368) (L 55215 189 168) (L 55216 190 811) (L 55217 190 812) (L 55218 193 198).
Lemma circuit3 : ExAluCore.wired tree3 u3 adder3.
Proof.
  split;[exact wired3|]. split;[vm_compute;repeat constructor;discriminate|].
  split;[vm_compute;repeat constructor;discriminate|]. split;reflexivity.
Qed.
Lemma output3 d st c : observed d st -> Bus.routed d st -> ExAluCore.controls st tree3 u3 c ->
  word st 55547 = ExAlu.result c (word st 236871) (word st 236873).
Proof. intros H I C. exact (ExAluCore.run _ _ _ _ _ _ H I circuit3 C). Qed.
