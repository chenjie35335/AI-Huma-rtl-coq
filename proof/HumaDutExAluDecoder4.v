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
From Huma Require Import HumaDutExAlu HumaDutExAluTree HumaDutExAluLogic HumaDutExAluSelect
  HumaDutExAluDecode HumaDutExMulWinner.
From Huma Require Import HumaDutExAluDecodeBus HumaDutExAluCore HumaDutExAluRows4
  HumaDutExAluUnit4 HumaDutExAluControl4.
From Huma Require Import HumaDutExAluDecoderCheck.
Module ExAluDecoder4.
Import ExAluDecode ExAluDecodeBus.
Definition spec4 := Spec (L 236888 849 916) (L 236889 849 917) (L 236894 849 922) (L 236892 849 920) (L 236901 849 929).
Definition n55550 := Eq (L 55550 7 744) Uop 1.
Definition n55553 := Eq (L 55553 7 718) Function3 0.
Definition n55555 := Eq (L 55555 7 720) Function3 2.
Definition n55568 := Eq (L 55568 7 732) Function7 16.
Definition n55552 := Neg (L 55552 7 716) (Input Immediate).
Definition n55569 := Gate (L 55569 29 54) true n55568 n55552.
Definition n55618 := Gate (L 55618 93 253) true n55555 n55569.
Definition n55619 := Gate (L 55619 103 1225) false n55553 n55618.
Definition n55557 := Eq (L 55557 7 722) Function3 4.
Definition n55620 := Gate (L 55620 93 254) true n55557 n55569.
Definition n55621 := Gate (L 55621 107 917) false n55619 n55620.
Definition n55559 := Eq (L 55559 7 724) Function3 6.
Definition n55622 := Gate (L 55622 93 255) true n55559 n55569.
Definition n55623 := Gate (L 55623 114 559) false n55621 n55622.
Definition n55551 := Eq (L 55551 7 745) Uop 16.
Definition n55699 := Neg (L 55699 30 32) n55551.
Definition n55624 := Gate (L 55624 29 34) true n55553 (Input Alternate).
Definition n55625 := Gate (L 55625 93 241) true n55624 n55552.
Definition n55650 := Gate (L 55650 29 38) false n55557 n55559.
Definition n55626 := Gate (L 55626 93 256) true n55569 n55650.
Definition n55627 := Gate (L 55627 29 37) false n55555 n55559.
Definition n55628 := Gate (L 55628 93 257) true n55569 n55627.
Definition n55578 := Eq (L 55578 7 733) Function7 5.
Definition n55570 := Gate (L 55570 29 55) true n55578 n55552.
Definition n55640 := Gate (L 55640 93 260) false n55569 n55570.
Definition n55637 := Neg (L 55637 103 1227) n55640.
Definition n55630 := Gate (L 55630 107 918) true n55555 n55637.
Definition n55556 := Eq (L 55556 7 721) Function3 3.
Definition n55631 := Neg (L 55631 93 259) n55570.
Definition n55632 := Gate (L 55632 103 1226) true n55556 n55631.
Definition n55560 := Eq (L 55560 7 725) Function3 7.
Definition n55616 := Eq (L 55616 7 735) Function7 4.
Definition n55571 := Gate (L 55571 29 57) true n55616 n55552.
Definition n55633 := Gate (L 55633 93 265) false n55570 n55571.
Definition n55634 := Neg (L 55634 103 1229) n55633.
Definition n55635 := Gate (L 55635 107 921) true n55560 n55634.
Definition n55554 := Eq (L 55554 7 719) Function3 1.
Definition n55562 := Eq (L 55562 7 727) Function7 36.
Definition n55575 := Gate (L 55575 29 42) true n55554 n55562.
Definition n55636 := Gate (L 55636 114 562) false n55635 n55575.
Definition n55638 := Gate (L 55638 107 919) true n55559 n55637.
Definition n55563 := Eq (L 55563 7 728) Function7 20.
Definition n55576 := Gate (L 55576 29 44) true n55554 n55563.
Definition n55639 := Gate (L 55639 114 560) false n55638 n55576.
Definition n55641 := Gate (L 55641 103 1228) false n55640 n55571.
Definition n55642 := Neg (L 55642 107 920) n55641.
Definition n55643 := Gate (L 55643 114 561) true n55557 n55642.
Definition n55564 := Eq (L 55564 7 729) Function7 52.
Definition n55577 := Gate (L 55577 29 47) true n55554 n55564.
Definition n55644 := Gate (L 55644 118 365) false n55643 n55577.
Definition n55566 := Eq (L 55566 7 731) Function7 32.
Definition n55567 := Gate (L 55567 29 53) true n55566 n55552.
Definition n55654 := Gate (L 55654 29 39) false n55559 n55560.
Definition n55645 := Gate (L 55645 93 245) false n55654 n55557.
Definition n55646 := Gate (L 55646 103 1211) true n55567 n55645.
Definition n55647 := Gate (L 55647 107 912) false n55646 n55575.
Definition n55648 := Gate (L 55648 93 246) false n55575 n55576.
Definition n55649 := Gate (L 55649 103 1212) false n55648 n55577.
Definition n55558 := Eq (L 55558 7 723) Function3 5.
Definition n55651 := Gate (L 55651 93 244) false n55650 n55558.
Definition n55652 := Gate (L 55652 103 1210) false n55651 n55560.
Definition n55653 := Gate (L 55653 107 911) true n55570 n55652.
Definition n55655 := Gate (L 55655 93 261) true n55570 n55654.
Definition n55657 := Gate (L 55657 29 40) false n55558 n55560.
Definition n55658 := Gate (L 55658 93 262) true n55570 n55657.
Definition n55561 := Eq (L 55561 7 726) Function7 0.
Definition n55572 := Gate (L 55572 29 41) true n55554 n55561.
Definition n55565 := Eq (L 55565 7 730) Function7 48.
Definition n55580 := Gate (L 55580 29 50) true n55554 n55565.
Definition n55574 := Gate (L 55574 93 249) true n55580 n55552.
Definition n55663 := Gate (L 55663 103 1215) false n55572 n55574.
Definition n55599 := Gate (L 55599 7 734) true (Input Alternate) (Input Immediate).
Definition n55600 := Gate (L 55600 93 252) false n55567 n55599.
Definition n55601 := Gate (L 55601 103 1224) false n55600 n55565.
Definition n55603 := Gate (L 55603 107 916) false n55601 n55562.
Definition n55604 := Gate (L 55604 29 49) true n55564 (Input Immediate).
Definition n55605 := Gate (L 55605 114 558) false n55603 n55604.
Definition n55606 := Gate (L 55606 29 46) true n55563 (Input Immediate).
Definition n55607 := Gate (L 55607 118 363) false n55605 n55606.
Definition n55608 := Gate (L 55608 121 350) false n55607 n55570.
Definition n55609 := Neg (L 55609 123 1041) n55608.
Definition n55610 := Gate (L 55610 129 489) true n55558 n55609.
Definition n55659 := Gate (L 55659 130 916) false n55663 n55610.
Definition n55582 := Gate (L 55582 29 51) false n55565 n55562.
Definition n55583 := Gate (L 55583 93 251) false n55582 n55564.
Definition n55584 := Gate (L 55584 103 1223) false n55583 n55563.
Definition n55585 := Neg (L 55585 107 915) n55584.
Definition n55586 := Gate (L 55586 114 557) true n55599 n55585.
Definition n55587 := Gate (L 55587 118 362) false n55567 n55586.
Definition n55588 := Gate (L 55588 121 349) true n55558 n55587.
Definition n55660 := Gate (L 55660 133 185) false n55659 n55588.
Definition n55589 := Gate (L 55589 29 52) true n55558 n55565.
Definition n55661 := Gate (L 55661 155 147) false n55660 n55589.
Definition n55614 := Gate (L 55614 7 717) true (Input WordForm) (Input Immediate).
Definition n55615 := Gate (L 55615 29 35) true n55614 n55554.
Definition n55617 := Gate (L 55617 93 242) true n55615 n55616.
Definition n55662 := Gate (L 55662 157 116) false n55661 n55617.
Definition n55664 := Gate (L 55664 107 913) false n55663 n55617.
Definition n55694 := Gate (L 55694 103 1216) false n55574 n55589.
Definition n55590 := Gate (L 55590 29 43) true n55558 n55562.
Definition n55665 := Gate (L 55665 93 266) true n55557 n55571.
Definition n55666 := Gate (L 55666 93 267) true n55560 n55571.
Definition n55581 := Gate (L 55581 93 250) true n55580 (Input Immediate).
Definition n55667 := Free (L 55667 7 738).
Definition n55668 := Gate (L 55668 103 1217) true n55581 n55667.
Definition n55669 := Free (L 55669 7 739).
Definition n55670 := Gate (L 55670 103 1218) true n55581 n55669.
Definition n55671 := Free (L 55671 7 740).
Definition n55672 := Gate (L 55672 103 1219) true n55581 n55671.
Definition n55673 := Free (L 55673 7 741).
Definition n55674 := Gate (L 55674 103 1220) true n55581 n55673.
Definition n55675 := Free (L 55675 7 742).
Definition n55676 := Gate (L 55676 103 1221) true n55581 n55675.
Definition n55591 := Gate (L 55591 29 48) true n55558 n55564.
Definition n55592 := Gate (L 55592 93 248) true n55591 (Input Immediate).
Definition n55593 := Free (L 55593 7 736).
Definition n55594 := Gate (L 55594 103 1214) true n55592 n55593.
Definition n55595 := Gate (L 55595 29 45) true n55558 n55563.
Definition n55596 := Gate (L 55596 93 247) true n55595 (Input Immediate).
Definition n55597 := Free (L 55597 7 737).
Definition n55598 := Gate (L 55598 103 1213) true n55596 n55597.
Definition n55579 := Gate (L 55579 29 56) true n55554 n55578.
Definition n55677 := Gate (L 55677 93 263) true n55555 n55570.
Definition n55678 := Gate (L 55678 93 264) true n55556 n55570.
Definition n55611 := Gate (L 55611 29 33) true (Input WordForm) n55552.
Definition n55612 := Gate (L 55612 93 240) true n55611 n55616.
Definition n55613 := Gate (L 55613 103 1207) true n55612 n55553.
Definition n55679 := Neg (L 55679 107 907) n55613.
Definition n55680 := Gate (L 55680 114 555) true (Input WordForm) n55679.
Definition n55696 := Neg (L 55696 103 1208) n55617.
Definition n55681 := Gate (L 55681 118 361) true n55680 n55696.
Definition n55682 := Gate (L 55682 29 36) false n55555 n55557.
Definition n55683 := Gate (L 55683 93 243) false n55682 n55559.
Definition n55685 := Gate (L 55685 103 1209) true n55569 n55683.
Definition n55686 := Neg (L 55686 107 910) n55685.
Definition n55687 := Gate (L 55687 121 348) true n55681 n55686.
Definition n55688 := Gate (L 55688 107 908) false n55613 n55617.
Definition n55689 := Gate (L 55689 93 258) true (Input WordForm) n55569.
Definition n55690 := Gate (L 55690 114 556) false n55688 n55689.
Definition n55691 := Gate (L 55691 130 917) true (Input WordForm) n55610.
Definition n55692 := Gate (L 55692 133 186) false n55690 n55691.
Definition n55693 := Gate (L 55693 123 1040) true (Input WordForm) n55588.
Definition n55695 := Gate (L 55695 107 914) true (Input WordForm) n55694.
Definition n55697 := Gate (L 55697 107 909) true (Input WordForm) n55696.
Definition n55698 := Gate (L 55698 103 1222) true (Input WordForm) n55581.
Definition circuit := Cone spec4 n55550 n55623 n55699
  (Join (Join (Join (Cell n55625) (Cell n55626)) (Join (Cell n55628) (Cell n55630))) (Join (Join (Join (Join (Join (Cell n55632) (Cell n55636)) (Join (Cell n55639) (Cell n55644))) (Join (Join (Cell n55647) (Cell n55649)) (Join (Cell n55653) (Cell n55655)))) (Join (Join (Join (Cell n55658) (Cell n55662)) (Join (Cell n55664) (Cell n55694))) (Join (Join (Cell n55588) (Cell n55590)) (Join (Cell n55665) (Cell n55666))))) (Join (Join (Join (Join (Cell n55668) (Cell n55670)) (Join (Cell n55672) (Cell n55674))) (Join (Join (Cell n55676) (Cell n55594)) (Join (Cell n55598) (Cell n55579)))) (Join (Join (Join (Cell n55677) (Cell n55678)) (Join (Cell n55687) (Cell n55692))) (Join (Join (Cell n55693) (Cell n55695)) (Join (Cell n55697) (Cell n55698))))))).
Lemma wiring : connected u4 (L 325390 118 364) circuit.
Proof.
  apply (ExAluDecoderCheck.connected_ok
    (List.repeat false 7 ++
     List.repeat true 1 ++
     List.repeat false 21 ++
     List.repeat true 2 ++
     List.repeat false 62 ++
     List.repeat true 1 ++
     List.repeat false 9 ++
     List.repeat true 1 ++
     List.repeat false 3 ++
     List.repeat true 1 ++
     List.repeat false 6 ++
     List.repeat true 1 ++
     List.repeat false 3 ++
     List.repeat true 1 ++
     List.repeat false 2 ++
     List.repeat true 1 ++
     List.repeat false 1 ++
     List.repeat true 1 ++
     List.repeat false 5 ++
     List.repeat true 2 ++
     List.repeat false 2 ++
     List.repeat true 1 ++
     List.repeat false 21 ++
     List.repeat true 1 ++
     List.repeat false 1 ++
     List.repeat true 1)).
  - intro f;destruct f;vm_compute;repeat constructor;discriminate.
  - vm_compute;reflexivity.
  - vm_compute;repeat constructor;discriminate.
Qed.
Lemma truth : table circuit.
Proof. intros st c; destruct c;vm_compute;repeat constructor. Qed.
Lemma decoded d st c : observed d st -> issued st u4 circuit c -> ExAluCore.controls st tree4 u4 c.
Proof.
  intros H I. exact (ExAluControl4.controls _ _ _ H (decode _ _ _ _ _ _ H wiring truth I)).
Qed.
End ExAluDecoder4.
