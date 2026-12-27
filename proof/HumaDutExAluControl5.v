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
From Huma Require Import HumaDutExAluSelect HumaDutExAluRows5 HumaDutExAluUnit5.
Module ExAluControl5.
Definition wiring := ExAluSelect.Wiring
  [(L 56525 161 348)]
  [(L 56524 162 275); (L 56523 161 347)]
  [(L 56522 161 346)]
  [(L 56521 193 212); (L 56520 190 887); (L 56519 190 8); (L 56518 163 378); (L 56517 162 273); (L 56515 161 345)]
  [(L 56514 162 272); (L 56513 161 344)].
Definition decoded st c := ExAluSelect.decode st u5 (L 325057 118 370) c.
Lemma checked : ExAluSelect.wired tree5 u5 (L 325057 118 370) wiring.
Proof. vm_compute; repeat constructor; discriminate. Qed.
Lemma controls d st c : observed d st -> decoded st c -> ExAluCore.controls st tree5 u5 c.
Proof. intro H. exact (ExAluSelect.controls _ _ H _ _ _ _ c checked). Qed.
End ExAluControl5.
