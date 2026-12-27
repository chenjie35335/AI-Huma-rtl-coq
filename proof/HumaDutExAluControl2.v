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
From Huma Require Import HumaDutExAluSelect HumaDutExAluRows2 HumaDutExAluUnit2.
Module ExAluControl2.
Definition wiring := ExAluSelect.Wiring
  [(L 55058 161 306)]
  [(L 55057 162 242); (L 55056 161 305)]
  [(L 55055 161 304)]
  [(L 55054 193 188); (L 55052 190 770); (L 55051 189 159); (L 55050 163 360); (L 55049 162 240); (L 55048 161 303)]
  [(L 55047 162 239); (L 55046 161 302)].
Definition decoded st c := ExAluSelect.decode st u2 (L 326306 118 352) c.
Lemma checked : ExAluSelect.wired tree2 u2 (L 326306 118 352) wiring.
Proof. vm_compute; repeat constructor; discriminate. Qed.
Lemma controls d st c : observed d st -> decoded st c -> ExAluCore.controls st tree2 u2 c.
Proof. intro H. exact (ExAluSelect.controls _ _ H _ _ _ _ c checked). Qed.
End ExAluControl2.
