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
From Huma Require Import HumaDutExAluSelect HumaDutExAluRows1 HumaDutExAluUnit1.
Module ExAluControl1.
Definition wiring := ExAluSelect.Wiring
  [(L 54557 161 292)]
  [(L 54556 162 231); (L 54555 161 291)]
  [(L 54554 161 290)]
  [(L 54553 193 180); (L 54552 190 731); (L 54551 189 152); (L 54549 163 354); (L 54548 162 229); (L 54547 161 289)]
  [(L 54546 162 228); (L 54545 161 288)].
Definition decoded st c := ExAluSelect.decode st u1 (L 326604 118 345) c.
Lemma checked : ExAluSelect.wired tree1 u1 (L 326604 118 345) wiring.
Proof. vm_compute; repeat constructor; discriminate. Qed.
Lemma controls d st c : observed d st -> decoded st c -> ExAluCore.controls st tree1 u1 c.
Proof. intro H. exact (ExAluSelect.controls _ _ H _ _ _ _ c checked). Qed.
End ExAluControl1.
