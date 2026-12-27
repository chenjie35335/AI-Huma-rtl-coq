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
From Huma Require Import HumaDutExAlu HumaDutExAluTree HumaDutExAluLogic HumaDutExAluCore HumaDutExAluAdd.
From Huma Require Import HumaDutExAluSelect HumaDutExAluRows3 HumaDutExAluUnit3.
Module ExAluControl3.
Definition wiring := ExAluSelect.Wiring
  [(L 55546 161 320)]
  [(L 55545 162 253); (L 55544 161 319)]
  [(L 55542 161 318)]
  [(L 55541 193 196); (L 55540 190 809); (L 55539 189 166); (L 55538 163 366); (L 55537 162 251); (L 55536 161 317)]
  [(L 55535 162 250); (L 55534 161 316)].
Definition decoded st c := ExAluSelect.decode st u3 (L 325840 118 358) c.
Lemma checked : ExAluSelect.wired tree3 u3 (L 325840 118 358) wiring.
Proof. vm_compute; repeat constructor; discriminate. Qed.
Lemma controls d st c : observed d st -> decoded st c -> ExAluCore.controls st tree3 u3 c.
Proof. intro H. exact (ExAluSelect.controls _ _ H _ _ _ _ c checked). Qed.
End ExAluControl3.
