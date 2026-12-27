From Coq Require Import btauto.Btauto.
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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutReadRoute HumaDutArbBus HumaDutReadTree.
From Huma Require Import HumaDutCapture HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextLine.
From Huma Require Import HumaDutPtwNextLineCheck.
From Huma Require Import HumaDutPtwNextLineCheck0 HumaDutPtwNextLineCheck1 HumaDutPtwNextLineCheck2
  HumaDutPtwNextLineCheck3 HumaDutPtwNextLineRead HumaDutPtwNextOneHot HumaDutPtwNextLayout
  HumaDutPtwNextRows HumaDutPtwNextCache HumaDutPtwNextThreshold HumaDutPtwNextTranslated HumaDutCsrIrq.
From Huma Require Import HumaDutPtwNextLineHit HumaDutPtwNextLineArray HumaDutStqWrite
  HumaDutWalkNextBarePhase HumaDutPtwNextLineMask.
From Huma Require Import HumaDutEdge.
From Huma Require Import HumaDutPtwNextLineLayout HumaDutPtwNextLineSource HumaDutPtwNextLineRefill
  HumaDutPtwNextWrite HumaDutPtwNextArray HumaDutPtwNextMask HumaDutPtwNextRecent HumaDutPtwNextPpn
  HumaDutMatchDiagTrace HumaDutMatchFtqEdge HumaDutPrfEdge HumaDutStq HumaDutPtwNextRefill.
From Huma Require Import HumaDutWalkNextBareTrace HumaDutPtwNextLineWrite HumaDutPtwNextOneHot HumaDutPtwNextPayload
  HumaDutPtwNextCanonical HumaDutPtwNextIwalk HumaDutInput HumaDutRetire.
From Huma Require Import HumaDutPtwNextLineHistory HumaDutPipelineVpnLayout HumaDutPipelineItlbGate HumaDutPtwNextHot.
From Huma Require Import HumaDutPipelineVpnGate HumaDutPtwNextDirect.
Module PipelineVpnLowGate.
Import PipelineVpnGate PipelineItlbGate PipelineVpnLayout Bus.
Definition low (t:tap):=Tap (key t) 20 (Some 0) (page t) (index t).
Definition cells4 (n:nat):=match n with
 | 0%nat => (Tap 159379 1 None 119 294, Tap 159376 1 None 58 63, Tap 159377 1 None 14 185, Tap 159378 1 None 115 269)
 | 1%nat => (Tap 159386 1 None 119 295, Tap 159383 1 None 58 64, Tap 159384 1 None 14 187, Tap 159385 1 None 115 271)
 | 2%nat => (Tap 159393 1 None 119 296, Tap 159390 1 None 58 65, Tap 159391 1 None 14 189, Tap 159392 1 None 115 273)
 | 3%nat => (Tap 159400 1 None 119 297, Tap 159397 1 None 58 66, Tap 159398 1 None 14 191, Tap 159399 1 None 115 275)
 | 4%nat => (Tap 159407 1 None 119 298, Tap 159404 1 None 58 67, Tap 159405 1 None 14 193, Tap 159406 1 None 115 277)
 | 5%nat => (Tap 159414 1 None 119 299, Tap 159411 1 None 58 68, Tap 159412 1 None 14 195, Tap 159413 1 None 115 279)
 | 6%nat => (Tap 159421 1 None 119 300, Tap 159418 1 None 58 69, Tap 159419 1 None 14 197, Tap 159420 1 None 115 281)
 | 7%nat => (Tap 159429 1 None 119 301, Tap 159426 1 None 58 70, Tap 159427 1 None 14 199, Tap 159428 1 None 115 283)
 | 8%nat => (Tap 159436 1 None 119 302, Tap 159433 1 None 58 71, Tap 159434 1 None 14 201, Tap 159435 1 None 115 285)
 | 9%nat => (Tap 159443 1 None 119 303, Tap 159440 1 None 58 72, Tap 159441 1 None 14 203, Tap 159442 1 None 115 287)
 | 10%nat => (Tap 159450 1 None 119 304, Tap 159447 1 None 58 73, Tap 159448 1 None 14 205, Tap 159449 1 None 115 289)
 | 11%nat => (Tap 159457 1 None 119 305, Tap 159454 1 None 58 74, Tap 159455 1 None 14 207, Tap 159456 1 None 115 291)
 | 12%nat => (Tap 159465 1 None 119 306, Tap 159462 1 None 58 75, Tap 159463 1 None 14 209, Tap 159464 1 None 115 293)
 | 13%nat => (Tap 159472 1 None 119 307, Tap 159469 1 None 58 76, Tap 159470 1 None 14 211, Tap 159471 1 None 115 295)
 | 14%nat => (Tap 159480 1 None 119 308, Tap 159477 1 None 58 77, Tap 159478 1 None 14 213, Tap 159479 1 None 115 297)
 | 15%nat => (Tap 159488 1 None 119 309, Tap 159485 1 None 58 78, Tap 159486 1 None 14 215, Tap 159487 1 None 115 299)
 | 16%nat => (Tap 159496 1 None 119 310, Tap 159493 1 None 58 79, Tap 159494 1 None 14 217, Tap 159495 1 None 115 301)
 | 17%nat => (Tap 159505 1 None 119 311, Tap 159502 1 None 58 80, Tap 159503 1 None 14 219, Tap 159504 1 None 115 303)
 | 18%nat => (Tap 159513 1 None 119 312, Tap 159510 1 None 58 81, Tap 159511 1 None 14 221, Tap 159512 1 None 115 305)
 | 19%nat => (Tap 159521 1 None 119 313, Tap 159518 1 None 58 82, Tap 159519 1 None 14 223, Tap 159520 1 None 115 307)
 | 20%nat => (Tap 159529 1 None 119 314, Tap 159526 1 None 58 83, Tap 159527 1 None 14 225, Tap 159528 1 None 115 309)
 | 21%nat => (Tap 159537 1 None 119 315, Tap 159534 1 None 58 84, Tap 159535 1 None 14 227, Tap 159536 1 None 115 311)
 | 22%nat => (Tap 159545 1 None 119 316, Tap 159542 1 None 58 85, Tap 159543 1 None 14 229, Tap 159544 1 None 115 313)
 | 23%nat => (Tap 159553 1 None 119 317, Tap 159550 1 None 58 86, Tap 159551 1 None 14 231, Tap 159552 1 None 115 315)
 | 24%nat => (Tap 159561 1 None 119 318, Tap 159558 1 None 58 87, Tap 159559 1 None 14 233, Tap 159560 1 None 115 317)
 | 25%nat => (Tap 159569 1 None 119 319, Tap 159566 1 None 58 88, Tap 159567 1 None 14 235, Tap 159568 1 None 115 319)
 | 26%nat => (Tap 159577 1 None 119 320, Tap 159574 1 None 58 89, Tap 159575 1 None 14 237, Tap 159576 1 None 115 321)
 | 27%nat => (Tap 159585 1 None 119 321, Tap 159582 1 None 58 90, Tap 159583 1 None 14 239, Tap 159584 1 None 115 323)
 | 28%nat => (Tap 159592 1 None 119 322, Tap 159589 1 None 58 91, Tap 159590 1 None 14 241, Tap 159591 1 None 115 325)
 | 29%nat => (Tap 159599 1 None 119 323, Tap 159596 1 None 58 92, Tap 159597 1 None 14 243, Tap 159598 1 None 115 327)
 | 30%nat => (Tap 159606 1 None 119 324, Tap 159603 1 None 58 93, Tap 159604 1 None 14 245, Tap 159605 1 None 115 329)
 | 31%nat => (Tap 159613 1 None 119 325, Tap 159610 1 None 58 94, Tap 159611 1 None 14 247, Tap 159612 1 None 115 331)
 | 32%nat => (Tap 159621 1 None 119 326, Tap 159618 1 None 58 95, Tap 159619 1 None 14 249, Tap 159620 1 None 115 333)
 | 33%nat => (Tap 159628 1 None 119 327, Tap 159625 1 None 58 96, Tap 159626 1 None 14 251, Tap 159627 1 None 115 335)
 | 34%nat => (Tap 159635 1 None 119 328, Tap 159632 1 None 58 97, Tap 159633 1 None 14 253, Tap 159634 1 None 115 337)
 | 35%nat => (Tap 159643 1 None 119 329, Tap 159640 1 None 58 98, Tap 159641 1 None 14 255, Tap 159642 1 None 115 339)
 | 36%nat => (Tap 159651 1 None 119 330, Tap 159648 1 None 58 99, Tap 159649 1 None 14 257, Tap 159650 1 None 115 341)
 | 37%nat => (Tap 159659 1 None 119 331, Tap 159656 1 None 58 100, Tap 159657 1 None 14 259, Tap 159658 1 None 115 343)
 | 38%nat => (Tap 159666 1 None 119 332, Tap 159663 1 None 58 101, Tap 159664 1 None 14 261, Tap 159665 1 None 115 345)
 | 39%nat => (Tap 159673 1 None 119 333, Tap 159670 1 None 58 102, Tap 159671 1 None 14 263, Tap 159672 1 None 115 347)
 | 40%nat => (Tap 159680 1 None 119 334, Tap 159677 1 None 58 103, Tap 159678 1 None 14 265, Tap 159679 1 None 115 349)
 | 41%nat => (Tap 159687 1 None 119 335, Tap 159684 1 None 58 104, Tap 159685 1 None 14 267, Tap 159686 1 None 115 351)
 | 42%nat => (Tap 159694 1 None 119 336, Tap 159691 1 None 58 105, Tap 159692 1 None 14 269, Tap 159693 1 None 115 353)
 | 43%nat => (Tap 159701 1 None 119 337, Tap 159698 1 None 58 106, Tap 159699 1 None 14 271, Tap 159700 1 None 115 355)
 | 44%nat => (Tap 159708 1 None 119 338, Tap 159705 1 None 58 107, Tap 159706 1 None 14 273, Tap 159707 1 None 115 357)
 | 45%nat => (Tap 159715 1 None 119 339, Tap 159712 1 None 58 108, Tap 159713 1 None 14 275, Tap 159714 1 None 115 359)
 | 46%nat => (Tap 159722 1 None 119 340, Tap 159719 1 None 58 109, Tap 159720 1 None 14 277, Tap 159721 1 None 115 361)
 | 47%nat => (Tap 159729 1 None 119 341, Tap 159726 1 None 58 110, Tap 159727 1 None 14 279, Tap 159728 1 None 115 363)
 | 48%nat => (Tap 159736 1 None 119 342, Tap 159733 1 None 58 111, Tap 159734 1 None 14 281, Tap 159735 1 None 115 365)
 | 49%nat => (Tap 159743 1 None 119 343, Tap 159740 1 None 58 112, Tap 159741 1 None 14 283, Tap 159742 1 None 115 367)
 | 50%nat => (Tap 159750 1 None 119 344, Tap 159747 1 None 58 113, Tap 159748 1 None 14 285, Tap 159749 1 None 115 369)
 | 51%nat => (Tap 159758 1 None 119 345, Tap 159755 1 None 58 114, Tap 159756 1 None 14 287, Tap 159757 1 None 115 371)
 | 52%nat => (Tap 159765 1 None 119 346, Tap 159762 1 None 58 115, Tap 159763 1 None 14 289, Tap 159764 1 None 115 373)
 | 53%nat => (Tap 159773 1 None 119 347, Tap 159770 1 None 58 116, Tap 159771 1 None 14 291, Tap 159772 1 None 115 375)
 | 54%nat => (Tap 159781 1 None 119 348, Tap 159778 1 None 58 117, Tap 159779 1 None 14 293, Tap 159780 1 None 115 377)
 | 55%nat => (Tap 159789 1 None 119 349, Tap 159786 1 None 58 118, Tap 159787 1 None 14 295, Tap 159788 1 None 115 379)
 | 56%nat => (Tap 159797 1 None 119 350, Tap 159794 1 None 58 119, Tap 159795 1 None 14 297, Tap 159796 1 None 115 381)
 | 57%nat => (Tap 159805 1 None 119 351, Tap 159802 1 None 58 120, Tap 159803 1 None 14 299, Tap 159804 1 None 115 383)
 | 58%nat => (Tap 159813 1 None 119 352, Tap 159810 1 None 58 121, Tap 159811 1 None 14 301, Tap 159812 1 None 115 385)
 | 59%nat => (Tap 159821 1 None 119 353, Tap 159818 1 None 58 122, Tap 159819 1 None 14 303, Tap 159820 1 None 115 387)
 | 60%nat => (Tap 159829 1 None 119 354, Tap 159826 1 None 58 123, Tap 159827 1 None 14 305, Tap 159828 1 None 115 389)
 | 61%nat => (Tap 159837 1 None 119 355, Tap 159834 1 None 58 124, Tap 159835 1 None 14 307, Tap 159836 1 None 115 391)
 | 62%nat => (Tap 159845 1 None 119 356, Tap 159842 1 None 58 125, Tap 159843 1 None 14 309, Tap 159844 1 None 115 393)
 | 63%nat => (Tap 159853 1 None 119 357, Tap 159850 1 None 58 126, Tap 159851 1 None 14 311, Tap 159852 1 None 115 395)
 | _ => (req,req,req,req) end.
Definition value (l:tap):=VExprBinOp VBinGe (sign (RV.num 0)) (sign (join 32 1 (RV.lit 31 0) (node (key l)))).
Definition checks (y c d e g l v:tap):=
 row_at cells (page y) (index y)=Some (assignment (key y) 1 (VExprCond (node (key c)) (RV.lit 1 0) (node (key d)))) /\
 located (page d) (index d) (key d) 1 /\
 row_at cells (page c) (index c)=Some (assignment (key c) 1 (VExprBinOp VBinLAnd (node (key e)) (node (key g)))) /\
 row_at cells (page e) (index e)=Some (assignment (key e) 1 (value l)) /\
 located (page l) (index l) (key l) 1 /\
 row_at cells (page g) (index g)=Some (assignment (key g) 1 (VExprBinOp VBinNEq (tap_expr 10 (low v)) (tap_expr 10 (low req)))) /\
 proper 10 (low v) /\ offset v=None /\ offset l=None.
Definition lvl n:=PtwLineArray.port (ReadZero.id (PtwLine.lev (PtwLine.row n))-2) 1.
Lemma pins4 n:(n<64)%nat -> let ' (c,d,e,g):=cells4 n in
 checks (snd (pins n)) c d e g (lvl n) (tag n).
Proof. do 64 (destruct n;[intro;vm_compute;repeat constructor;discriminate|]);lia. Qed.
Lemma early:checks (Tap 330099 1 None 122 348) (Tap 160004 1 None 119 359) (Tap 160001 1 None 58 137)
 (Tap 160002 1 None 14 329) (Tap 160003 1 None 115 399) (Tap 271562 1 None 874 310) (Tap 262132 20 None 867 322).
Proof. vm_compute;repeat constructor;discriminate. Qed.
End PipelineVpnLowGate.

