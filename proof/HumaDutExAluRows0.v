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
From Huma Require Import HumaDutExAlu HumaDutExMulMask HumaDutExMulWinner HumaDutArbGate HumaDutArbMerge.
From Huma Require Import HumaDutExAluTree.
Import ExMulMask ExAluTree.
Definition tree0 := Mux
  (Arm (pin 53740 193 174 32) (plain (L 327209 118 339) 1) (L 54039 195 183) (L 54039 195 183))
  (Arm (Cat (Lit 31 0) (pin 54038 161 273 1)) (plain (L 54068 161 278) 1) (L 54041 162 221) (L 54042 196 538))
  (Arm (pin 53765 197 301 32) (plain (L 54067 162 220) 1) (L 54043 217 12) (L 54044 218 244))
  [(Arm (pin 54031 163 347 32) (ReadZero.t (L 327211 160 218) 36 25) (L 54045 189 144) (L 54046 222 227)); (Arm (Cat (Cat (Cat (Cat (Cat (pin 53835 196 570 1) (pin 53834 196 569 1)) (Cat (pin 53833 196 568 1) (pin 53832 196 567 1))) (Cat (Cat (pin 53831 196 566 1) (pin 53830 196 565 1)) (Cat (pin 53829 196 564 1) (pin 53828 196 563 1)))) (Cat (Cat (Cat (pin 53827 196 562 1) (pin 53825 196 561 1)) (Cat (pin 53824 196 560 1) (pin 53823 196 559 1))) (Cat (Cat (pin 53822 196 558 1) (pin 53821 196 557 1)) (Cat (pin 53820 196 556 1) (pin 53819 196 555 1))))) (Cat (Cat (Cat (Cat (pin 53818 196 554 1) (pin 53817 196 553 1)) (Cat (pin 53816 196 552 1) (pin 53815 196 551 1))) (Cat (Cat (pin 53814 196 550 1) (pin 53813 196 549 1)) (Cat (pin 53812 196 548 1) (pin 53811 196 547 1)))) (Cat (Cat (Cat (pin 53810 196 546 1) (pin 53809 196 545 1)) (Cat (pin 53808 196 544 1) (pin 53807 196 543 1))) (Cat (Cat (pin 53806 196 542 1) (pin 53805 196 541 1)) (Cat (pin 53804 196 540 1) (pin 53803 196 539 1)))))) (ReadZero.t (L 327211 160 218) 36 22) (L 54047 197 306) (L 54048 247 118)); (Arm (Cat (Lit 31 0) (pin 53803 196 539 1)) (ReadZero.t (L 327211 160 218) 36 18) (L 54049 197 305) (L 54050 250 195)); (Arm (pin 54032 161 272 32) (plain (L 54065 161 276) 1) (L 54051 162 219) (L 54052 251 45)); (Arm (pin 54030 358 52 32) (plain (L 54064 193 172) 1) (L 54053 359 76) (L 54054 360 74)); (Arm (pin 54037 270 398 32) (plain (L 54058 162 217) 1) (L 54055 277 68) (L 54056 360 441))]
  (L 54056 360 441) (L 327211 160 218) (L 54070 365 101).
Lemma wired0 : wired tree0.
Proof. vm_compute; repeat constructor; discriminate. Qed.
