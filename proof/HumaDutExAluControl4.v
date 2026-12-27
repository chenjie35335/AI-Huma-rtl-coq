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
From Huma Require Import HumaDutExAluSelect HumaDutExAluRows4 HumaDutExAluUnit4.
Module ExAluControl4.
Definition wiring := ExAluSelect.Wiring
  [(L 56034 161 334)]
  [(L 56033 162 264); (L 56032 161 333)]
  [(L 56031 161 332)]
  [(L 56030 193 204); (L 56029 190 848); (L 56028 190 1); (L 56027 163 372); (L 56026 162 262); (L 56025 161 331)]
  [(L 56024 162 261); (L 56022 161 330)].
Definition decoded st c := ExAluSelect.decode st u4 (L 325390 118 364) c.
Lemma checked : ExAluSelect.wired tree4 u4 (L 325390 118 364) wiring.
Proof. vm_compute; repeat constructor; discriminate. Qed.
Lemma controls d st c : observed d st -> decoded st c -> ExAluCore.controls st tree4 u4 c.
Proof. intro H. exact (ExAluSelect.controls _ _ H _ _ _ _ c checked). Qed.
End ExAluControl4.
