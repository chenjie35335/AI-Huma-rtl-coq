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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutStateNextBundlePins HumaDutStateNextBundle HumaDutPc
 HumaDutStateNextRefine HumaDutStateNextOverwrite HumaDutStateNextCollision
 HumaDutArb HumaDutArbWriter HumaDutArbHistory HumaDutArbResults HumaDutArbReplay HumaDutPrfWriter.
From Huma Require Import HumaDutStateNextTimeline HumaDutStateNextVisible
 HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutWbRobOrigin HumaDutWbRobRetained
 HumaDutRobDonePhysical HumaDutRobDoneCursor HumaDutRobDonePort HumaDutMatchDispatch.
From Huma Require Import HumaDutStateNextOwner HumaDutStateNextProducer HumaDutWbRobEdge
  HumaDutWbRobAlloc HumaDutWbRobTagTrace HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutStateNextLocal HumaDutStateNextAge HumaDutStateNextInvariant
 HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite
 HumaDutWbRobEnqueue HumaDutWbRobOwned HumaDutWbRobDispatch HumaDutWbRobGeneration
 HumaDutWbRobHistory HumaDutWbRobOrdinary HumaDutRobDoneEnqueue HumaDutRobDoneRetention
 HumaDutRobDoneAllocation HumaDutRobDoneSurvivor HumaDutRobDoneHistory.
From Huma Require Import HumaDutWbRobMask HumaDutGprOrigin HumaDutGprOriginCert
 HumaDutGprOriginMatch HumaDutMatchDecode HumaDutTrapLogic HumaDutReadRoute.
From Huma Require Import HumaDutGprOriginCommit HumaDutSqNextReplay HumaDutSqNextDispatch
 HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutMatchPipeEdge HumaDutMatchRoutes HumaDutMatchPath
 HumaDutMatchMux HumaDutMatchReplay HumaDutWbRobRest HumaDutWbRobCapture HumaDutStq
 HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutSqNextControl HumaDutSqNextPermit HumaDutMemReadyPermit
 HumaDutStqFastTypeOpen HumaDutStqFastTypeScPath HumaDutReclaim HumaDutCsrIrq HumaDutSqNextPins
 HumaDutLoadAddress HumaDutArbBus HumaDutStqTrace HumaDutReadRoute.
From Huma Require Import HumaDutStqArray HumaDutGprPermitPins.
Module StqFastTypeQWbBank.
Import WbRobMask GprPermitFast.
Definition whole (l:link) := Tap (id l) 1 None (ReadZero.page l) (idx l).
Definition bank := (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94783 109 663)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94778 109 661))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94773 109 659)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94768 109 657)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94762 109 655)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94757 109 653))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94752 109 651)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94747 109 649))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94742 109 647)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94737 109 645))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94731 109 643)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94726 109 641)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94721 109 639)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94716 109 637))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94711 109 635)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94706 109 633)))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94700 109 631)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94695 109 629))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94690 109 627)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94685 109 625)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94680 109 623)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94675 109 621))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94669 109 619)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94664 109 617))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94659 109 615)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94654 109 613))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94649 109 611)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94644 109 609)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94638 109 607)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94633 109 605))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94628 109 603)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94623 109 601))))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94618 109 599)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94613 109 597))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94607 109 595)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94602 109 593)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94597 109 591)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94592 109 589))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94587 109 587)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94582 109 585))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94576 109 583)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94571 109 581))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94566 109 579)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94561 109 577)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94556 109 575)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94551 109 573))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94545 109 571)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94540 109 569)))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94535 109 567)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94530 109 565))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94525 109 563)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94520 109 561)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94514 109 559)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94509 109 557))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94504 109 555)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94499 109 553))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94494 109 551)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94489 109 549))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94483 109 547)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94478 109 545)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94473 109 543)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94468 109 541))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94463 109 539)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94458 109 537))))))))).
Record route := Route { wbp:link; sc:link; enabled:link; final:link }.
Definition routes: list route := [
 (Route (ReadZero.L 247263 856 753) (ReadZero.L 94456 11 236) (ReadZero.L 94457 43 1) (ReadZero.L 94458 109 537));
 (Route (ReadZero.L 247571 856 1061) (ReadZero.L 94461 11 259) (ReadZero.L 94462 43 7) (ReadZero.L 94463 109 539));
 (Route (ReadZero.L 247879 856 1369) (ReadZero.L 94466 11 282) (ReadZero.L 94467 43 13) (ReadZero.L 94468 109 541));
 (Route (ReadZero.L 248187 857 120) (ReadZero.L 94471 11 305) (ReadZero.L 94472 43 19) (ReadZero.L 94473 109 543));
 (Route (ReadZero.L 248495 857 428) (ReadZero.L 94476 11 328) (ReadZero.L 94477 43 25) (ReadZero.L 94478 109 545));
 (Route (ReadZero.L 248803 857 736) (ReadZero.L 94481 11 351) (ReadZero.L 94482 43 31) (ReadZero.L 94483 109 547));
 (Route (ReadZero.L 248943 857 876) (ReadZero.L 94487 11 374) (ReadZero.L 94488 43 37) (ReadZero.L 94489 109 549));
 (Route (ReadZero.L 248971 857 904) (ReadZero.L 94492 11 397) (ReadZero.L 94493 43 43) (ReadZero.L 94494 109 551));
 (Route (ReadZero.L 248999 857 932) (ReadZero.L 94497 11 420) (ReadZero.L 94498 43 49) (ReadZero.L 94499 109 553));
 (Route (ReadZero.L 249027 857 960) (ReadZero.L 94502 11 443) (ReadZero.L 94503 43 55) (ReadZero.L 94504 109 555));
 (Route (ReadZero.L 247291 856 781) (ReadZero.L 94507 11 466) (ReadZero.L 94508 43 61) (ReadZero.L 94509 109 557));
 (Route (ReadZero.L 247319 856 809) (ReadZero.L 94512 11 489) (ReadZero.L 94513 43 67) (ReadZero.L 94514 109 559));
 (Route (ReadZero.L 247347 856 837) (ReadZero.L 94518 11 512) (ReadZero.L 94519 43 73) (ReadZero.L 94520 109 561));
 (Route (ReadZero.L 247375 856 865) (ReadZero.L 94523 11 535) (ReadZero.L 94524 43 79) (ReadZero.L 94525 109 563));
 (Route (ReadZero.L 247403 856 893) (ReadZero.L 94528 11 558) (ReadZero.L 94529 43 85) (ReadZero.L 94530 109 565));
 (Route (ReadZero.L 247431 856 921) (ReadZero.L 94533 11 581) (ReadZero.L 94534 43 91) (ReadZero.L 94535 109 567));
 (Route (ReadZero.L 247459 856 949) (ReadZero.L 94538 11 604) (ReadZero.L 94539 43 97) (ReadZero.L 94540 109 569));
 (Route (ReadZero.L 247487 856 977) (ReadZero.L 94543 11 627) (ReadZero.L 94544 43 103) (ReadZero.L 94545 109 571));
 (Route (ReadZero.L 247515 856 1005) (ReadZero.L 94549 11 650) (ReadZero.L 94550 43 109) (ReadZero.L 94551 109 573));
 (Route (ReadZero.L 247543 856 1033) (ReadZero.L 94554 11 673) (ReadZero.L 94555 43 115) (ReadZero.L 94556 109 575));
 (Route (ReadZero.L 247599 856 1089) (ReadZero.L 94559 11 696) (ReadZero.L 94560 43 121) (ReadZero.L 94561 109 577));
 (Route (ReadZero.L 247627 856 1117) (ReadZero.L 94564 11 719) (ReadZero.L 94565 43 127) (ReadZero.L 94566 109 579));
 (Route (ReadZero.L 247655 856 1145) (ReadZero.L 94569 11 742) (ReadZero.L 94570 43 133) (ReadZero.L 94571 109 581));
 (Route (ReadZero.L 247683 856 1173) (ReadZero.L 94574 11 765) (ReadZero.L 94575 43 139) (ReadZero.L 94576 109 583));
 (Route (ReadZero.L 247711 856 1201) (ReadZero.L 94580 11 788) (ReadZero.L 94581 43 145) (ReadZero.L 94582 109 585));
 (Route (ReadZero.L 247739 856 1229) (ReadZero.L 94585 11 811) (ReadZero.L 94586 43 151) (ReadZero.L 94587 109 587));
 (Route (ReadZero.L 247767 856 1257) (ReadZero.L 94590 11 834) (ReadZero.L 94591 43 157) (ReadZero.L 94592 109 589));
 (Route (ReadZero.L 247795 856 1285) (ReadZero.L 94595 11 857) (ReadZero.L 94596 43 163) (ReadZero.L 94597 109 591));
 (Route (ReadZero.L 247823 856 1313) (ReadZero.L 94600 11 880) (ReadZero.L 94601 43 169) (ReadZero.L 94602 109 593));
 (Route (ReadZero.L 247851 856 1341) (ReadZero.L 94605 11 903) (ReadZero.L 94606 43 175) (ReadZero.L 94607 109 595));
 (Route (ReadZero.L 247907 856 1397) (ReadZero.L 94611 11 926) (ReadZero.L 94612 43 181) (ReadZero.L 94613 109 597));
 (Route (ReadZero.L 247935 856 1425) (ReadZero.L 94616 11 949) (ReadZero.L 94617 43 187) (ReadZero.L 94618 109 599));
 (Route (ReadZero.L 247963 856 1453) (ReadZero.L 94621 11 972) (ReadZero.L 94622 43 193) (ReadZero.L 94623 109 601));
 (Route (ReadZero.L 247991 856 1481) (ReadZero.L 94626 11 995) (ReadZero.L 94627 43 199) (ReadZero.L 94628 109 603));
 (Route (ReadZero.L 248019 856 1509) (ReadZero.L 94631 11 1018) (ReadZero.L 94632 43 205) (ReadZero.L 94633 109 605));
 (Route (ReadZero.L 248047 856 1537) (ReadZero.L 94636 11 1041) (ReadZero.L 94637 43 211) (ReadZero.L 94638 109 607));
 (Route (ReadZero.L 248075 857 8) (ReadZero.L 94642 11 1064) (ReadZero.L 94643 43 217) (ReadZero.L 94644 109 609));
 (Route (ReadZero.L 248103 857 36) (ReadZero.L 94647 11 1087) (ReadZero.L 94648 43 223) (ReadZero.L 94649 109 611));
 (Route (ReadZero.L 248131 857 64) (ReadZero.L 94652 11 1110) (ReadZero.L 94653 43 229) (ReadZero.L 94654 109 613));
 (Route (ReadZero.L 248159 857 92) (ReadZero.L 94657 11 1133) (ReadZero.L 94658 43 235) (ReadZero.L 94659 109 615));
 (Route (ReadZero.L 248215 857 148) (ReadZero.L 94662 11 1156) (ReadZero.L 94663 43 241) (ReadZero.L 94664 109 617));
 (Route (ReadZero.L 248243 857 176) (ReadZero.L 94667 11 1179) (ReadZero.L 94668 43 247) (ReadZero.L 94669 109 619));
 (Route (ReadZero.L 248271 857 204) (ReadZero.L 94673 11 1202) (ReadZero.L 94674 43 253) (ReadZero.L 94675 109 621));
 (Route (ReadZero.L 248299 857 232) (ReadZero.L 94678 11 1225) (ReadZero.L 94679 43 259) (ReadZero.L 94680 109 623));
 (Route (ReadZero.L 248327 857 260) (ReadZero.L 94683 11 1248) (ReadZero.L 94684 43 265) (ReadZero.L 94685 109 625));
 (Route (ReadZero.L 248355 857 288) (ReadZero.L 94688 11 1271) (ReadZero.L 94689 43 271) (ReadZero.L 94690 109 627));
 (Route (ReadZero.L 248383 857 316) (ReadZero.L 94693 12 0) (ReadZero.L 94694 43 277) (ReadZero.L 94695 109 629));
 (Route (ReadZero.L 248411 857 344) (ReadZero.L 94698 12 23) (ReadZero.L 94699 43 283) (ReadZero.L 94700 109 631));
 (Route (ReadZero.L 248439 857 372) (ReadZero.L 94704 12 46) (ReadZero.L 94705 43 289) (ReadZero.L 94706 109 633));
 (Route (ReadZero.L 248467 857 400) (ReadZero.L 94709 12 69) (ReadZero.L 94710 43 295) (ReadZero.L 94711 109 635));
 (Route (ReadZero.L 248523 857 456) (ReadZero.L 94714 12 92) (ReadZero.L 94715 43 301) (ReadZero.L 94716 109 637));
 (Route (ReadZero.L 248551 857 484) (ReadZero.L 94719 12 115) (ReadZero.L 94720 43 307) (ReadZero.L 94721 109 639));
 (Route (ReadZero.L 248579 857 512) (ReadZero.L 94724 12 138) (ReadZero.L 94725 43 313) (ReadZero.L 94726 109 641));
 (Route (ReadZero.L 248607 857 540) (ReadZero.L 94729 12 161) (ReadZero.L 94730 43 319) (ReadZero.L 94731 109 643));
 (Route (ReadZero.L 248635 857 568) (ReadZero.L 94735 12 184) (ReadZero.L 94736 43 325) (ReadZero.L 94737 109 645));
 (Route (ReadZero.L 248663 857 596) (ReadZero.L 94740 12 207) (ReadZero.L 94741 44 1) (ReadZero.L 94742 109 647));
 (Route (ReadZero.L 248691 857 624) (ReadZero.L 94745 12 230) (ReadZero.L 94746 44 7) (ReadZero.L 94747 109 649));
 (Route (ReadZero.L 248719 857 652) (ReadZero.L 94750 12 253) (ReadZero.L 94751 44 13) (ReadZero.L 94752 109 651));
 (Route (ReadZero.L 248747 857 680) (ReadZero.L 94755 12 276) (ReadZero.L 94756 44 19) (ReadZero.L 94757 109 653));
 (Route (ReadZero.L 248775 857 708) (ReadZero.L 94760 12 299) (ReadZero.L 94761 44 25) (ReadZero.L 94762 109 655));
 (Route (ReadZero.L 248831 857 764) (ReadZero.L 94766 12 322) (ReadZero.L 94767 44 31) (ReadZero.L 94768 109 657));
 (Route (ReadZero.L 248859 857 792) (ReadZero.L 94771 12 345) (ReadZero.L 94772 44 37) (ReadZero.L 94773 109 659));
 (Route (ReadZero.L 248887 857 820) (ReadZero.L 94776 12 368) (ReadZero.L 94777 44 43) (ReadZero.L 94778 109 661));
 (Route (ReadZero.L 248915 857 848) (ReadZero.L 94781 12 391) (ReadZero.L 94782 44 49) (ReadZero.L 94783 109 663))].
Definition line i:=nth i routes (hd (Route  (ReadZero.L 0 0 0) (ReadZero.L 0 0 0) (ReadZero.L 0 0 0) (ReadZero.L 0 0 0)) routes).
Definition alive i := Tap 117591 128 (Some (Z.of_nat i)) 105 66.
Definition both (a b:RV.expr) :=VExprBinOp VBinLAnd a b.
Definition check f i :=
 let p:=line i in
 shape_b f (wbp p) 1 && shape_b f (sc p) 1 &&
 (id (wbp p)=?StqArray.base (Z.of_nat i)+24) &&
 drives_b f (enabled p) 1 (both (op (wbp p)) (op (sc p))) &&
 drives_b f (final p) 1 (both (op (enabled p)) (tap_expr 1 (alive i))) &&
 match ArbBus.field bank (Z.of_nat i) 1 with
 | Some (Some t)=> match offset t with None=> key t=?id (final p) | _=>false end
 | _=>false end.
Definition pages := [11;12;43;44;109;856;857]%nat.
Lemma checked : forallb (check (cache pages)) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma path i : (i<64)%nat ->
 let p:=line i in atwidth (wbp p) 1 /\ atwidth (sc p) 1 /\
 id (wbp p)=StqArray.base (Z.of_nat i)+24 /\
 drives (enabled p) 1 (both (op (wbp p)) (op (sc p))) /\
 drives (final p) 1 (both (op (enabled p)) (tap_expr 1 (alive i))) /\
 exists t, ArbBus.field bank (Z.of_nat i) 1=Some (Some t) /\ offset t=None /\ key t=id (final p).
Proof.
 intro I. pose proof (proj1 (forallb_forall _ _) checked i (proj2 (in_seq 64 0 i) ltac:(lia))) as C.
 unfold check in C. rewrite !andb_true_iff,Z.eqb_eq in C.
 destruct C as [[[[[A B] D] E] F] G].
 apply shape_ok in A,B. apply drives_ok in E,F.
 unfold shape,eqn_at in A,B,E,F. rewrite cache_ok in A,B,E,F.
 refine (conj A (conj B (conj D (conj E (conj F _))))).
 destruct (ArbBus.field _ _ _) as [[t|]|] eqn:T;try discriminate.
 destruct (offset t) eqn:R;try discriminate. exists t. apply Z.eqb_eq in G. auto.
Qed.
Lemma width : ArbBus.width bank=64.
Proof. reflexivity. Qed.
Lemma valid : ArbBus.valid bank.
Proof. vm_compute;repeat constructor. Qed.
End StqFastTypeQWbBank.
