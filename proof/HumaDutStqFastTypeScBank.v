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
Module StqFastTypeScBank.
Import WbRobMask GprPermitFast.
Definition whole (l:link) := Tap (id l) 1 None (ReadZero.page l) (idx l).
Definition bank := (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94780 109 662)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94775 109 660))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94770 109 658)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94764 109 656)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94759 109 654)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94754 109 652))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94749 109 650)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94744 109 648))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94739 109 646)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94733 109 644))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94728 109 642)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94723 109 640)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94718 109 638)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94713 109 636))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94708 109 634)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94702 109 632)))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94697 109 630)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94692 109 628))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94687 109 626)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94682 109 624)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94677 109 622)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94671 109 620))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94666 109 618)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94661 109 616))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94656 109 614)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94651 109 612))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94646 109 610)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94640 109 608)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94635 109 606)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94630 109 604))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94625 109 602)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94620 109 600))))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94615 109 598)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94609 109 596))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94604 109 594)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94599 109 592)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94594 109 590)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94589 109 588))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94584 109 586)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94578 109 584))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94573 109 582)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94568 109 580))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94563 109 578)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94558 109 576)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94553 109 574)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94547 109 572))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94542 109 570)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94537 109 568)))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94532 109 566)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94527 109 564))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94522 109 562)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94516 109 560)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94511 109 558)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94506 109 556))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94501 109 554)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94496 109 552))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94491 109 550)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94485 109 548))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94480 109 546)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94475 109 544)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94470 109 542)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94465 109 540))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 94460 109 538)))
 (ArbBus.Wire 1 (whole (ReadZero.L 94453 109 536))))))))).
Record route := Route { wbp:link; sc:link; enabled:link; final:link }.
Definition routes: list route := [
 (Route (ReadZero.L 247263 856 753) (ReadZero.L 247247 856 737) (ReadZero.L 94452 11 240) (ReadZero.L 94453 109 536));
 (Route (ReadZero.L 247571 856 1061) (ReadZero.L 247555 856 1045) (ReadZero.L 94459 11 263) (ReadZero.L 94460 109 538));
 (Route (ReadZero.L 247879 856 1369) (ReadZero.L 247863 856 1353) (ReadZero.L 94464 11 286) (ReadZero.L 94465 109 540));
 (Route (ReadZero.L 248187 857 120) (ReadZero.L 248171 857 104) (ReadZero.L 94469 11 309) (ReadZero.L 94470 109 542));
 (Route (ReadZero.L 248495 857 428) (ReadZero.L 248479 857 412) (ReadZero.L 94474 11 332) (ReadZero.L 94475 109 544));
 (Route (ReadZero.L 248803 857 736) (ReadZero.L 248787 857 720) (ReadZero.L 94479 11 355) (ReadZero.L 94480 109 546));
 (Route (ReadZero.L 248943 857 876) (ReadZero.L 248927 857 860) (ReadZero.L 94484 11 378) (ReadZero.L 94485 109 548));
 (Route (ReadZero.L 248971 857 904) (ReadZero.L 248955 857 888) (ReadZero.L 94490 11 401) (ReadZero.L 94491 109 550));
 (Route (ReadZero.L 248999 857 932) (ReadZero.L 248983 857 916) (ReadZero.L 94495 11 424) (ReadZero.L 94496 109 552));
 (Route (ReadZero.L 249027 857 960) (ReadZero.L 249011 857 944) (ReadZero.L 94500 11 447) (ReadZero.L 94501 109 554));
 (Route (ReadZero.L 247291 856 781) (ReadZero.L 247275 856 765) (ReadZero.L 94505 11 470) (ReadZero.L 94506 109 556));
 (Route (ReadZero.L 247319 856 809) (ReadZero.L 247303 856 793) (ReadZero.L 94510 11 493) (ReadZero.L 94511 109 558));
 (Route (ReadZero.L 247347 856 837) (ReadZero.L 247331 856 821) (ReadZero.L 94515 11 516) (ReadZero.L 94516 109 560));
 (Route (ReadZero.L 247375 856 865) (ReadZero.L 247359 856 849) (ReadZero.L 94521 11 539) (ReadZero.L 94522 109 562));
 (Route (ReadZero.L 247403 856 893) (ReadZero.L 247387 856 877) (ReadZero.L 94526 11 562) (ReadZero.L 94527 109 564));
 (Route (ReadZero.L 247431 856 921) (ReadZero.L 247415 856 905) (ReadZero.L 94531 11 585) (ReadZero.L 94532 109 566));
 (Route (ReadZero.L 247459 856 949) (ReadZero.L 247443 856 933) (ReadZero.L 94536 11 608) (ReadZero.L 94537 109 568));
 (Route (ReadZero.L 247487 856 977) (ReadZero.L 247471 856 961) (ReadZero.L 94541 11 631) (ReadZero.L 94542 109 570));
 (Route (ReadZero.L 247515 856 1005) (ReadZero.L 247499 856 989) (ReadZero.L 94546 11 654) (ReadZero.L 94547 109 572));
 (Route (ReadZero.L 247543 856 1033) (ReadZero.L 247527 856 1017) (ReadZero.L 94552 11 677) (ReadZero.L 94553 109 574));
 (Route (ReadZero.L 247599 856 1089) (ReadZero.L 247583 856 1073) (ReadZero.L 94557 11 700) (ReadZero.L 94558 109 576));
 (Route (ReadZero.L 247627 856 1117) (ReadZero.L 247611 856 1101) (ReadZero.L 94562 11 723) (ReadZero.L 94563 109 578));
 (Route (ReadZero.L 247655 856 1145) (ReadZero.L 247639 856 1129) (ReadZero.L 94567 11 746) (ReadZero.L 94568 109 580));
 (Route (ReadZero.L 247683 856 1173) (ReadZero.L 247667 856 1157) (ReadZero.L 94572 11 769) (ReadZero.L 94573 109 582));
 (Route (ReadZero.L 247711 856 1201) (ReadZero.L 247695 856 1185) (ReadZero.L 94577 11 792) (ReadZero.L 94578 109 584));
 (Route (ReadZero.L 247739 856 1229) (ReadZero.L 247723 856 1213) (ReadZero.L 94583 11 815) (ReadZero.L 94584 109 586));
 (Route (ReadZero.L 247767 856 1257) (ReadZero.L 247751 856 1241) (ReadZero.L 94588 11 838) (ReadZero.L 94589 109 588));
 (Route (ReadZero.L 247795 856 1285) (ReadZero.L 247779 856 1269) (ReadZero.L 94593 11 861) (ReadZero.L 94594 109 590));
 (Route (ReadZero.L 247823 856 1313) (ReadZero.L 247807 856 1297) (ReadZero.L 94598 11 884) (ReadZero.L 94599 109 592));
 (Route (ReadZero.L 247851 856 1341) (ReadZero.L 247835 856 1325) (ReadZero.L 94603 11 907) (ReadZero.L 94604 109 594));
 (Route (ReadZero.L 247907 856 1397) (ReadZero.L 247891 856 1381) (ReadZero.L 94608 11 930) (ReadZero.L 94609 109 596));
 (Route (ReadZero.L 247935 856 1425) (ReadZero.L 247919 856 1409) (ReadZero.L 94614 11 953) (ReadZero.L 94615 109 598));
 (Route (ReadZero.L 247963 856 1453) (ReadZero.L 247947 856 1437) (ReadZero.L 94619 11 976) (ReadZero.L 94620 109 600));
 (Route (ReadZero.L 247991 856 1481) (ReadZero.L 247975 856 1465) (ReadZero.L 94624 11 999) (ReadZero.L 94625 109 602));
 (Route (ReadZero.L 248019 856 1509) (ReadZero.L 248003 856 1493) (ReadZero.L 94629 11 1022) (ReadZero.L 94630 109 604));
 (Route (ReadZero.L 248047 856 1537) (ReadZero.L 248031 856 1521) (ReadZero.L 94634 11 1045) (ReadZero.L 94635 109 606));
 (Route (ReadZero.L 248075 857 8) (ReadZero.L 248059 856 1549) (ReadZero.L 94639 11 1068) (ReadZero.L 94640 109 608));
 (Route (ReadZero.L 248103 857 36) (ReadZero.L 248087 857 20) (ReadZero.L 94645 11 1091) (ReadZero.L 94646 109 610));
 (Route (ReadZero.L 248131 857 64) (ReadZero.L 248115 857 48) (ReadZero.L 94650 11 1114) (ReadZero.L 94651 109 612));
 (Route (ReadZero.L 248159 857 92) (ReadZero.L 248143 857 76) (ReadZero.L 94655 11 1137) (ReadZero.L 94656 109 614));
 (Route (ReadZero.L 248215 857 148) (ReadZero.L 248199 857 132) (ReadZero.L 94660 11 1160) (ReadZero.L 94661 109 616));
 (Route (ReadZero.L 248243 857 176) (ReadZero.L 248227 857 160) (ReadZero.L 94665 11 1183) (ReadZero.L 94666 109 618));
 (Route (ReadZero.L 248271 857 204) (ReadZero.L 248255 857 188) (ReadZero.L 94670 11 1206) (ReadZero.L 94671 109 620));
 (Route (ReadZero.L 248299 857 232) (ReadZero.L 248283 857 216) (ReadZero.L 94676 11 1229) (ReadZero.L 94677 109 622));
 (Route (ReadZero.L 248327 857 260) (ReadZero.L 248311 857 244) (ReadZero.L 94681 11 1252) (ReadZero.L 94682 109 624));
 (Route (ReadZero.L 248355 857 288) (ReadZero.L 248339 857 272) (ReadZero.L 94686 11 1275) (ReadZero.L 94687 109 626));
 (Route (ReadZero.L 248383 857 316) (ReadZero.L 248367 857 300) (ReadZero.L 94691 12 4) (ReadZero.L 94692 109 628));
 (Route (ReadZero.L 248411 857 344) (ReadZero.L 248395 857 328) (ReadZero.L 94696 12 27) (ReadZero.L 94697 109 630));
 (Route (ReadZero.L 248439 857 372) (ReadZero.L 248423 857 356) (ReadZero.L 94701 12 50) (ReadZero.L 94702 109 632));
 (Route (ReadZero.L 248467 857 400) (ReadZero.L 248451 857 384) (ReadZero.L 94707 12 73) (ReadZero.L 94708 109 634));
 (Route (ReadZero.L 248523 857 456) (ReadZero.L 248507 857 440) (ReadZero.L 94712 12 96) (ReadZero.L 94713 109 636));
 (Route (ReadZero.L 248551 857 484) (ReadZero.L 248535 857 468) (ReadZero.L 94717 12 119) (ReadZero.L 94718 109 638));
 (Route (ReadZero.L 248579 857 512) (ReadZero.L 248563 857 496) (ReadZero.L 94722 12 142) (ReadZero.L 94723 109 640));
 (Route (ReadZero.L 248607 857 540) (ReadZero.L 248591 857 524) (ReadZero.L 94727 12 165) (ReadZero.L 94728 109 642));
 (Route (ReadZero.L 248635 857 568) (ReadZero.L 248619 857 552) (ReadZero.L 94732 12 188) (ReadZero.L 94733 109 644));
 (Route (ReadZero.L 248663 857 596) (ReadZero.L 248647 857 580) (ReadZero.L 94738 12 211) (ReadZero.L 94739 109 646));
 (Route (ReadZero.L 248691 857 624) (ReadZero.L 248675 857 608) (ReadZero.L 94743 12 234) (ReadZero.L 94744 109 648));
 (Route (ReadZero.L 248719 857 652) (ReadZero.L 248703 857 636) (ReadZero.L 94748 12 257) (ReadZero.L 94749 109 650));
 (Route (ReadZero.L 248747 857 680) (ReadZero.L 248731 857 664) (ReadZero.L 94753 12 280) (ReadZero.L 94754 109 652));
 (Route (ReadZero.L 248775 857 708) (ReadZero.L 248759 857 692) (ReadZero.L 94758 12 303) (ReadZero.L 94759 109 654));
 (Route (ReadZero.L 248831 857 764) (ReadZero.L 248815 857 748) (ReadZero.L 94763 12 326) (ReadZero.L 94764 109 656));
 (Route (ReadZero.L 248859 857 792) (ReadZero.L 248843 857 776) (ReadZero.L 94769 12 349) (ReadZero.L 94770 109 658));
 (Route (ReadZero.L 248887 857 820) (ReadZero.L 248871 857 804) (ReadZero.L 94774 12 372) (ReadZero.L 94775 109 660));
 (Route (ReadZero.L 248915 857 848) (ReadZero.L 248899 857 832) (ReadZero.L 94779 12 395) (ReadZero.L 94780 109 662))].
Definition line i:=nth i routes (hd (Route  (ReadZero.L 0 0 0) (ReadZero.L 0 0 0) (ReadZero.L 0 0 0) (ReadZero.L 0 0 0)) routes).
Definition alive i := Tap 117591 128 (Some (Z.of_nat i)) 105 66.
Definition both (a b:RV.expr) :=VExprBinOp VBinLAnd a b.
Definition check f i :=
 let p:=line i in
 shape_b f (wbp p) 1 && shape_b f (sc p) 1 &&
 (id (sc p)=?StqArray.base (Z.of_nat i)+8) &&
 drives_b f (enabled p) 1 (both (op (wbp p)) (op (sc p))) &&
 drives_b f (final p) 1 (both (op (enabled p)) (tap_expr 1 (alive i))) &&
 match ArbBus.field bank (Z.of_nat i) 1 with
 | Some (Some t)=> match offset t with None=> key t=?id (final p) | _=>false end
 | _=>false end.
Definition pages := [11;12;109;856;857]%nat.
Lemma checked : forallb (check (cache pages)) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma path i : (i<64)%nat ->
 let p:=line i in atwidth (wbp p) 1 /\ atwidth (sc p) 1 /\
 id (sc p)=StqArray.base (Z.of_nat i)+8 /\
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
End StqFastTypeScBank.
