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
Definition tree1 := Mux
  (Arm (pin 54230 193 182 32) (plain (L 326604 118 345) 1) (L 54528 195 201) (L 54528 195 201))
  (Arm (Cat (Lit 31 0) (pin 54527 161 287 1)) (plain (L 54557 161 292) 1) (L 54529 162 232) (L 54530 196 577))
  (Arm (pin 54254 197 308 32) (plain (L 54556 162 231) 1) (L 54531 217 17) (L 54532 218 249))
  [(Arm (pin 54519 163 353 32) (ReadZero.t (L 326606 160 220) 36 25) (L 54533 189 151) (L 54534 222 232)); (Arm (Cat (Cat (Cat (Cat (Cat (pin 54323 196 609 1) (pin 54322 196 608 1)) (Cat (pin 54321 196 607 1) (pin 54320 196 606 1))) (Cat (Cat (pin 54319 196 605 1) (pin 54318 196 604 1)) (Cat (pin 54317 196 603 1) (pin 54316 196 602 1)))) (Cat (Cat (Cat (pin 54315 196 601 1) (pin 54314 196 600 1)) (Cat (pin 54313 196 599 1) (pin 54312 196 598 1))) (Cat (Cat (pin 54311 196 597 1) (pin 54310 196 596 1)) (Cat (pin 54309 196 595 1) (pin 54308 196 594 1))))) (Cat (Cat (Cat (Cat (pin 54307 196 593 1) (pin 54305 196 592 1)) (Cat (pin 54304 196 591 1) (pin 54303 196 590 1))) (Cat (Cat (pin 54302 196 589 1) (pin 54301 196 588 1)) (Cat (pin 54300 196 587 1) (pin 54299 196 586 1)))) (Cat (Cat (Cat (pin 54298 196 585 1) (pin 54297 196 584 1)) (Cat (pin 54296 196 583 1) (pin 54295 196 582 1))) (Cat (Cat (pin 54294 196 581 1) (pin 54293 196 580 1)) (Cat (pin 54292 196 579 1) (pin 54291 196 578 1)))))) (ReadZero.t (L 326606 160 220) 36 22) (L 54535 197 313) (L 54536 247 123)); (Arm (Cat (Lit 31 0) (pin 54291 196 578 1)) (ReadZero.t (L 326606 160 220) 36 18) (L 54537 197 312) (L 54538 250 200)); (Arm (pin 54520 161 286 32) (plain (L 54554 161 290) 1) (L 54539 162 230) (L 54540 251 50)); (Arm (pin 54518 358 53 32) (plain (L 54553 193 180) 1) (L 54541 359 77) (L 54542 360 75)); (Arm (pin 54526 270 402 32) (plain (L 54546 162 228) 1) (L 54543 277 72) (L 54544 360 442))]
  (L 54544 360 442) (L 326606 160 220) (L 54558 365 102).
Lemma wired1 : wired tree1.
Proof. vm_compute; repeat constructor; discriminate. Qed.
