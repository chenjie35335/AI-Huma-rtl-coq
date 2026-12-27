From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneWinner HumaDutRobDoneGrant HumaDutRobDoneHead
 HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutInput HumaDutRetire HumaDutWbBase.
From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextPacket HumaDutRobDoneIssue
 HumaDutNpcNextHistory HumaDutNpcNextOrigin HumaDutNpcNextPort HumaDutNpcNextLife
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract.
From Huma Require Import HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond.
From Huma Require Import HumaDutReadZero HumaDutExAluWinner HumaDutPrfEdge HumaDutPc.
From Huma Require Import HumaDutNpcNextDirect HumaDutNpcNextIndirect HumaDutNpcNextField HumaDutNpcNextImm
  HumaDutStatusBits HumaDutExMulProduct HumaDutLoadHistory HumaDutPclenDecode HumaDutPclenIdu HumaDutMatchDecodeBus.
From Huma Require Import HumaDutNpcDeepFormats HumaDutNpcDeepVector HumaDutArb HumaDutArbGate
  HumaDutStqFastTypeTree HumaDutStqFastTypePins HumaDutStqFastTypeGate HumaDutStqFastTypeEval
  HumaDutGprPositiveBit HumaDutMatchFtqLogic.
From Huma Require Import HumaDutNpcDeepDecode.
Module NpcDeepPins.
Import NpcDeepDecode ReadZero StqFastTypeTree StqFastTypePins.
Definition view0 := Pins (L 134957 506 152) (L 134961 506 153) (L 134974 506 154) (L 134985 506 155) (L 134991 506 156) (L 135006 506 157) (L 135017 506 158) (L 134965 508 796) (L 134983 511 86) (L 134986 513 167) (L 134997 517 207) (L 135012 519 33) (L 135023 521 156) (L 135168 523 18).
Definition view1 := Pins (L 137485 506 176) (L 137499 506 177) (L 137519 506 178) (L 137541 506 179) (L 137548 506 180) (L 137556 506 181) (L 137574 506 182) (L 137508 509 1) (L 137530 511 103) (L 137547 513 183) (L 137549 517 216) (L 137565 519 42) (L 137582 521 165) (L 137653 523 27).
Definition view2 := Pins (L 140043 506 200) (L 140049 506 201) (L 140057 506 202) (L 140062 506 203) (L 140068 506 204) (L 140076 506 205) (L 140081 506 206) (L 140050 509 10) (L 140061 511 105) (L 140063 513 184) (L 140074 517 217) (L 140078 519 43) (L 140084 521 166) (L 140141 523 28).
Definition view3 := Pins (L 142527 506 224) (L 142545 506 225) (L 142551 506 226) (L 142562 506 227) (L 142567 506 228) (L 142569 506 229) (L 142571 506 230) (L 142550 509 19) (L 142556 511 107) (L 142564 513 185) (L 142568 517 218) (L 142570 519 44) (L 142572 521 167) (L 142670 523 29).
Definition view4 := Pins (L 145019 506 248) (L 145025 506 249) (L 145036 506 250) (L 145046 506 251) (L 145055 506 252) (L 145062 506 253) (L 145078 506 254) (L 145033 509 28) (L 145041 511 109) (L 145049 513 186) (L 145059 517 219) (L 145069 519 45) (L 145089 521 168) (L 145189 523 30).
Definition view5 := Pins (L 147546 507 0) (L 147560 507 1) (L 147568 507 2) (L 147576 507 3) (L 147583 507 4) (L 147600 507 5) (L 147605 507 6) (L 147563 509 37) (L 147573 511 111) (L 147577 513 187) (L 147591 517 220) (L 147604 519 46) (L 147608 521 169) (L 147743 523 31).
Definition view6 := Pins (L 150067 507 24) (L 150076 507 25) (L 150091 507 26) (L 150105 507 27) (L 150125 507 28) (L 150145 507 29) (L 150165 507 30) (L 150084 509 46) (L 150101 511 113) (L 150116 513 188) (L 150135 517 221) (L 150156 519 47) (L 150166 521 170) (L 150254 523 32).
Definition view7 := Pins (L 152621 507 48) (L 152638 507 49) (L 152655 507 50) (L 152669 507 51) (L 152671 507 52) (L 152682 507 53) (L 152685 507 54) (L 152645 509 55) (L 152662 511 115) (L 152670 513 189) (L 152675 517 222) (L 152684 519 48) (L 152687 521 171) (L 152750 523 33).
Definition pin i := nth i [view0;view1;view2;view3;view4;view5;view6;view7] view0.
Definition checked i := let x:=port i in circuit (pin i) (root (bits x)) (queue x) (valid x).
Lemma verify i : (i<8)%nat -> checked i.
Proof.
  intro I. do 8 (destruct i;[unfold checked,circuit;cbv zeta;
    repeat match goal with |- _ /\ _ => split end;vm_compute;reflexivity|]);lia.
Qed.
End NpcDeepPins.
