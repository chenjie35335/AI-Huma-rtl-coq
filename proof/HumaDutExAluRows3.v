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
Definition tree3 := Mux
  (Arm (pin 55218 193 198 32) (plain (L 325840 118 358) 1) (L 55517 195 237) (L 55517 195 237))
  (Arm (Cat (Lit 31 0) (pin 55515 161 315 1)) (plain (L 55546 161 320) 1) (L 55518 162 254) (L 55519 196 655))
  (Arm (pin 55242 197 322 32) (plain (L 55545 162 253) 1) (L 55520 217 27) (L 55521 218 259))
  [(Arm (pin 55508 163 365 32) (ReadZero.t (L 325841 160 224) 36 25) (L 55522 189 165) (L 55523 222 242)); (Arm (Cat (Cat (Cat (Cat (Cat (pin 55312 196 687 1) (pin 55311 196 686 1)) (Cat (pin 55310 196 685 1) (pin 55309 196 684 1))) (Cat (Cat (pin 55308 196 683 1) (pin 55307 196 682 1)) (Cat (pin 55306 196 681 1) (pin 55305 196 680 1)))) (Cat (Cat (Cat (pin 55304 196 679 1) (pin 55303 196 678 1)) (Cat (pin 55302 196 677 1) (pin 55301 196 676 1))) (Cat (Cat (pin 55300 196 675 1) (pin 55298 196 674 1)) (Cat (pin 55297 196 673 1) (pin 55296 196 672 1))))) (Cat (Cat (Cat (Cat (pin 55295 196 671 1) (pin 55294 196 670 1)) (Cat (pin 55293 196 669 1) (pin 55292 196 668 1))) (Cat (Cat (pin 55291 196 667 1) (pin 55290 196 666 1)) (Cat (pin 55289 196 665 1) (pin 55288 196 664 1)))) (Cat (Cat (Cat (pin 55287 196 663 1) (pin 55286 196 662 1)) (Cat (pin 55285 196 661 1) (pin 55284 196 660 1))) (Cat (Cat (pin 55283 196 659 1) (pin 55282 196 658 1)) (Cat (pin 55281 196 657 1) (pin 55280 196 656 1)))))) (ReadZero.t (L 325841 160 224) 36 22) (L 55524 197 327) (L 55525 247 133)); (Arm (Cat (Lit 31 0) (pin 55280 196 656 1)) (ReadZero.t (L 325841 160 224) 36 18) (L 55526 197 326) (L 55527 250 210)); (Arm (pin 55509 161 314 32) (plain (L 55542 161 318) 1) (L 55528 162 252) (L 55529 251 60)); (Arm (pin 55507 358 55 32) (plain (L 55541 193 196) 1) (L 55530 359 79) (L 55531 360 77)); (Arm (pin 55514 270 410 32) (plain (L 55535 162 250) 1) (L 55532 277 80) (L 55533 360 444))]
  (L 55533 360 444) (L 325841 160 224) (L 55547 365 104).
Lemma wired3 : wired tree3.
Proof. vm_compute; repeat constructor; discriminate. Qed.
