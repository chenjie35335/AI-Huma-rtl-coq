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
From Huma Require Import HumaDutNpcDeepGate HumaDutNpcDeepRelay HumaDutExMulMask.
From Huma Require Import HumaDutNpcDeepPacket.
From Huma Require Import HumaDutNpcDeepPartWinner HumaDutNpcDeepJointOther HumaDutNpcNextLowTable HumaDutNpcNextGates
 HumaDutNpcNextOther HumaDutWbRob HumaDutWbRobSelect HumaDutWbRobLanes HumaDutWbRobLoadRows HumaDutWbRobLoadFire
 HumaDutWbRobRest HumaDutWbRobEdge HumaDutNpcDeepJointIsolation HumaDutNpcNextPending.
From Huma Require Import HumaDutNpcDeepPartLoad HumaDutExLoadMux HumaDutExLoadPaths
 HumaDutSqNextSignals HumaDutSqNextMonitors HumaDutLdOwnerLive HumaDutLdOwnerRead HumaDutLdOwnerUnique
 HumaDutLdOwnerHistory HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutSqNextDispatch HumaDutNpcNextDispatch
 HumaDutNpcNextExpect HumaDutNpcDeepJointSilent.
From Huma Require Import HumaDutExLoadArray HumaDutLdOwnerUpdate HumaDutNpcDeepLifeWindow
 HumaDutMatchDecodeBus HumaDutSqNextGeneration HumaDutPipelineOrigin HumaDutNpcDeepLdOrigin
 HumaDutExLoadAgHistory HumaDutExLoadAgUpdate HumaDutExLoadAgSelect HumaDutExLoadAgFinal HumaDutExLoadAgPath.
From Huma Require Import HumaDutNpcDeepLdGate HumaDutNpcDeepLdState HumaDutNpcDeepLdWindow
 HumaDutNpcDeepLdFlush HumaDutNpcDeepLdMmio HumaDutExLoadAgPins HumaDutLdOwnerPins
 HumaDutStq HumaDutNpcBankCheck HumaDutResultCheck.
From Huma Require Import HumaDutNpcDeepLdEval.
From Huma Require Import HumaDutNpcDeepLdKeep HumaDutNpcDeepLdAg HumaDutExLoadBits.
Module NpcDeepLdEligible.
Import ReadZero NpcBankCheck NpcDeepLdEval.
Definition whole l:=Tap (id l) 1 None (ReadZero.page l) (idx l).
Record row:=Row {cur:link;fast:link;late:link;mm:link;go:link;waits:link}.
Definition direct:=(ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 155476 13 1085)))
 (ArbBus.Wire 1 (whole (L 155022 13 1076))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 154615 13 1067)))
 (ArbBus.Wire 1 (whole (L 154218 13 1058)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 153809 13 1049)))
 (ArbBus.Wire 1 (whole (L 153408 13 1040))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 153005 13 1029)))
 (ArbBus.Wire 1 (whole (L 152610 13 1020))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 152198 13 1010)))
 (ArbBus.Wire 1 (whole (L 151762 13 1001))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 151341 13 992)))
 (ArbBus.Wire 1 (whole (L 150953 13 983)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 150555 13 974)))
 (ArbBus.Wire 1 (whole (L 150169 13 965))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 149763 13 956)))
 (ArbBus.Wire 1 (whole (L 149326 13 947)))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 148892 13 938)))
 (ArbBus.Wire 1 (whole (L 148511 13 929))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 148112 13 920)))
 (ArbBus.Wire 1 (whole (L 147726 13 911)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 147326 13 902)))
 (ArbBus.Wire 1 (whole (L 146892 13 893))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 146455 13 884)))
 (ArbBus.Wire 1 (whole (L 146068 13 875))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 145668 13 866)))
 (ArbBus.Wire 1 (whole (L 145291 13 857))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 144883 13 848)))
 (ArbBus.Wire 1 (whole (L 144449 13 839)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 144014 13 830)))
 (ArbBus.Wire 1 (whole (L 143627 13 821))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 143225 13 812)))
 (ArbBus.Wire 1 (whole (L 142839 13 803))))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 142446 13 794)))
 (ArbBus.Wire 1 (whole (L 142015 13 785))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 141578 13 776)))
 (ArbBus.Wire 1 (whole (L 141178 13 767)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 140783 13 758)))
 (ArbBus.Wire 1 (whole (L 140387 13 749))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 139993 13 740)))
 (ArbBus.Wire 1 (whole (L 139577 13 731))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 139143 13 722)))
 (ArbBus.Wire 1 (whole (L 138727 13 713))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 138338 13 704)))
 (ArbBus.Wire 1 (whole (L 137938 13 695)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 137552 13 686)))
 (ArbBus.Wire 1 (whole (L 137144 13 677))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 136707 13 668)))
 (ArbBus.Wire 1 (whole (L 136276 13 659)))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 135894 13 650)))
 (ArbBus.Wire 1 (whole (L 135495 13 641))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 135107 13 632)))
 (ArbBus.Wire 1 (whole (L 134709 13 623)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 134273 13 614)))
 (ArbBus.Wire 1 (whole (L 133836 13 605))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 133452 13 596)))
 (ArbBus.Wire 1 (whole (L 133054 13 587))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 132675 13 578)))
 (ArbBus.Wire 1 (whole (L 132299 13 568))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 131882 13 559)))
 (ArbBus.Wire 1 (whole (L 131480 13 550)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 131080 13 541)))
 (ArbBus.Wire 1 (whole (L 130667 13 532))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 130253 13 523)))
 (ArbBus.Wire 1 (whole (L 129837 13 450))))))))).
Definition queued:=(ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 155477 13 1086)))
 (ArbBus.Wire 1 (whole (L 155023 13 1077))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 154616 13 1068)))
 (ArbBus.Wire 1 (whole (L 154219 13 1059)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 153810 13 1050)))
 (ArbBus.Wire 1 (whole (L 153409 13 1041))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 153006 13 1030)))
 (ArbBus.Wire 1 (whole (L 152611 13 1021))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 152199 13 1011)))
 (ArbBus.Wire 1 (whole (L 151764 13 1002))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 151342 13 993)))
 (ArbBus.Wire 1 (whole (L 150954 13 984)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 150556 13 975)))
 (ArbBus.Wire 1 (whole (L 150170 13 966))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 149764 13 957)))
 (ArbBus.Wire 1 (whole (L 149327 13 948)))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 148893 13 939)))
 (ArbBus.Wire 1 (whole (L 148512 13 930))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 148113 13 921)))
 (ArbBus.Wire 1 (whole (L 147728 13 912)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 147327 13 903)))
 (ArbBus.Wire 1 (whole (L 146893 13 894))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 146456 13 885)))
 (ArbBus.Wire 1 (whole (L 146069 13 876))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 145669 13 867)))
 (ArbBus.Wire 1 (whole (L 145292 13 858))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 144884 13 849)))
 (ArbBus.Wire 1 (whole (L 144450 13 840)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 144015 13 831)))
 (ArbBus.Wire 1 (whole (L 143628 13 822))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 143226 13 813)))
 (ArbBus.Wire 1 (whole (L 142840 13 804))))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 142447 13 795)))
 (ArbBus.Wire 1 (whole (L 142016 13 786))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 141579 13 777)))
 (ArbBus.Wire 1 (whole (L 141179 13 768)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 140784 13 759)))
 (ArbBus.Wire 1 (whole (L 140388 13 750))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 139994 13 741)))
 (ArbBus.Wire 1 (whole (L 139579 13 732))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 139144 13 723)))
 (ArbBus.Wire 1 (whole (L 138728 13 714))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 138339 13 705)))
 (ArbBus.Wire 1 (whole (L 137939 13 696)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 137553 13 687)))
 (ArbBus.Wire 1 (whole (L 137145 13 678))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 136708 13 669)))
 (ArbBus.Wire 1 (whole (L 136277 13 660)))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 135895 13 651)))
 (ArbBus.Wire 1 (whole (L 135497 13 642))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 135108 13 633)))
 (ArbBus.Wire 1 (whole (L 134710 13 624)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 134274 13 615)))
 (ArbBus.Wire 1 (whole (L 133837 13 606))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 133453 13 597)))
 (ArbBus.Wire 1 (whole (L 133055 13 588))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 132676 13 579)))
 (ArbBus.Wire 1 (whole (L 132300 13 569))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 131883 13 560)))
 (ArbBus.Wire 1 (whole (L 131482 13 551)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 131081 13 542)))
 (ArbBus.Wire 1 (whole (L 130668 13 533))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 130254 13 524)))
 (ArbBus.Wire 1 (whole (L 129838 13 451))))))))).
Definition device:=(ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 155283 104 793)))
 (ArbBus.Wire 1 (whole (L 154867 104 792))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 154458 104 791)))
 (ArbBus.Wire 1 (whole (L 154056 104 790)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 153652 104 789)))
 (ArbBus.Wire 1 (whole (L 153256 104 788))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 152861 104 787)))
 (ArbBus.Wire 1 (whole (L 152463 104 786))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 152026 104 785)))
 (ArbBus.Wire 1 (whole (L 151590 104 784))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 151195 104 783)))
 (ArbBus.Wire 1 (whole (L 150798 104 782)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 150405 104 781)))
 (ArbBus.Wire 1 (whole (L 150013 104 780))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 149592 104 779)))
 (ArbBus.Wire 1 (whole (L 149155 104 778)))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 148745 104 777)))
 (ArbBus.Wire 1 (whole (L 148355 104 776))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 147955 104 775)))
 (ArbBus.Wire 1 (whole (L 147562 104 774)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 147156 104 773)))
 (ArbBus.Wire 1 (whole (L 146720 104 772))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 146294 104 771)))
 (ArbBus.Wire 1 (whole (L 145909 104 770))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 145512 104 769)))
 (ArbBus.Wire 1 (whole (L 145123 104 768))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 144720 104 767)))
 (ArbBus.Wire 1 (whole (L 144284 104 766)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 143851 104 765)))
 (ArbBus.Wire 1 (whole (L 143467 104 764))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 143067 104 763)))
 (ArbBus.Wire 1 (whole (L 142683 104 762))))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 142285 104 761)))
 (ArbBus.Wire 1 (whole (L 141849 104 760))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 141411 104 759)))
 (ArbBus.Wire 1 (whole (L 141026 104 758)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 140625 104 757)))
 (ArbBus.Wire 1 (whole (L 140245 104 756))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 139842 104 755)))
 (ArbBus.Wire 1 (whole (L 139407 104 754))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 138972 104 753)))
 (ArbBus.Wire 1 (whole (L 138581 104 752))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 138180 104 751)))
 (ArbBus.Wire 1 (whole (L 137793 104 750)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 137399 104 749)))
 (ArbBus.Wire 1 (whole (L 136973 104 748))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 136536 104 747)))
 (ArbBus.Wire 1 (whole (L 136133 104 746)))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 135740 104 745)))
 (ArbBus.Wire 1 (whole (L 135341 104 744))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 134946 104 743)))
 (ArbBus.Wire 1 (whole (L 134538 104 742)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 134100 104 741)))
 (ArbBus.Wire 1 (whole (L 133680 104 740))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 133291 104 739)))
 (ArbBus.Wire 1 (whole (L 132896 104 738))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 132532 104 737)))
 (ArbBus.Wire 1 (whole (L 132144 104 736))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 131711 104 735)))
 (ArbBus.Wire 1 (whole (L 131326 104 734)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 130918 104 733)))
 (ArbBus.Wire 1 (whole (L 130504 104 732))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 130095 104 731)))
 (ArbBus.Wire 1 (whole (L 129672 104 730))))))))).
Definition pages:=[13;95;104;108;855;856]%nat.
Definition pins:=[Row (L 245642 855 791) (L 129837 13 450) (L 129838 13 451) (L 129672 104 730) (L 129977 95 4) (L 129671 13 448);
Row (L 245917 855 1066) (L 130253 13 523) (L 130254 13 524) (L 130095 104 731) (L 130388 95 5) (L 130094 13 521);
Row (L 246192 855 1341) (L 130667 13 532) (L 130668 13 533) (L 130504 104 732) (L 130802 95 6) (L 130503 13 530);
Row (L 246467 855 1616) (L 131080 13 541) (L 131081 13 542) (L 130918 104 733) (L 131217 95 7) (L 130917 13 539);
Row (L 246742 856 232) (L 131480 13 550) (L 131482 13 551) (L 131326 104 734) (L 131605 95 8) (L 131325 13 548);
Row (L 247017 856 507) (L 131882 13 559) (L 131883 13 560) (L 131711 104 735) (L 132028 95 9) (L 131710 13 557);
Row (L 247142 856 632) (L 132299 13 568) (L 132300 13 569) (L 132144 104 736) (L 132427 95 10) (L 132143 13 566);
Row (L 247167 856 657) (L 132675 13 578) (L 132676 13 579) (L 132532 104 737) (L 132789 95 11) (L 132531 13 576);
Row (L 247192 856 682) (L 133054 13 587) (L 133055 13 588) (L 132896 104 738) (L 133183 95 12) (L 132894 13 585);
Row (L 247217 856 707) (L 133452 13 596) (L 133453 13 597) (L 133291 104 739) (L 133580 95 13) (L 133290 13 594);
Row (L 245667 855 816) (L 133836 13 605) (L 133837 13 606) (L 133680 104 740) (L 133975 95 14) (L 133679 13 603);
Row (L 245692 855 841) (L 134273 13 614) (L 134274 13 615) (L 134100 104 741) (L 134412 95 15) (L 134099 13 612);
Row (L 245717 855 866) (L 134709 13 623) (L 134710 13 624) (L 134538 104 742) (L 134845 95 16) (L 134537 13 621);
Row (L 245742 855 891) (L 135107 13 632) (L 135108 13 633) (L 134946 104 743) (L 135243 95 17) (L 134945 13 630);
Row (L 245767 855 916) (L 135495 13 641) (L 135497 13 642) (L 135341 104 744) (L 135625 95 18) (L 135340 13 639);
Row (L 245792 855 941) (L 135894 13 650) (L 135895 13 651) (L 135740 104 745) (L 136028 95 19) (L 135739 13 648);
Row (L 245817 855 966) (L 136276 13 659) (L 136277 13 660) (L 136133 104 746) (L 136412 95 20) (L 136132 13 657);
Row (L 245842 855 991) (L 136707 13 668) (L 136708 13 669) (L 136536 104 747) (L 136848 95 21) (L 136535 13 666);
Row (L 245867 855 1016) (L 137144 13 677) (L 137145 13 678) (L 136973 104 748) (L 137284 95 22) (L 136971 13 675);
Row (L 245892 855 1041) (L 137552 13 686) (L 137553 13 687) (L 137399 104 749) (L 137689 95 23) (L 137398 13 684);
Row (L 245942 855 1091) (L 137938 13 695) (L 137939 13 696) (L 137793 104 750) (L 138069 95 24) (L 137792 13 693);
Row (L 245967 855 1116) (L 138338 13 704) (L 138339 13 705) (L 138180 104 751) (L 138468 95 25) (L 138179 13 702);
Row (L 245992 855 1141) (L 138727 13 713) (L 138728 13 714) (L 138581 104 752) (L 138854 95 26) (L 138580 13 711);
Row (L 246017 855 1166) (L 139143 13 722) (L 139144 13 723) (L 138972 104 753) (L 139289 95 27) (L 138971 13 720);
Row (L 246042 855 1191) (L 139577 13 731) (L 139579 13 732) (L 139407 104 754) (L 139724 95 28) (L 139406 13 729);
Row (L 246067 855 1216) (L 139993 13 740) (L 139994 13 741) (L 139842 104 755) (L 140124 95 29) (L 139841 13 738);
Row (L 246092 855 1241) (L 140387 13 749) (L 140388 13 750) (L 140245 104 756) (L 140513 95 30) (L 140244 13 747);
Row (L 246117 855 1266) (L 140783 13 758) (L 140784 13 759) (L 140625 104 757) (L 140910 95 31) (L 140624 13 756);
Row (L 246142 855 1291) (L 141178 13 767) (L 141179 13 768) (L 141026 104 758) (L 141292 95 32) (L 141024 13 765);
Row (L 246167 855 1316) (L 141578 13 776) (L 141579 13 777) (L 141411 104 759) (L 141723 95 33) (L 141410 13 774);
Row (L 246217 855 1366) (L 142015 13 785) (L 142016 13 786) (L 141849 104 760) (L 142160 95 34) (L 141848 13 783);
Row (L 246242 855 1391) (L 142446 13 794) (L 142447 13 795) (L 142285 104 761) (L 142566 95 35) (L 142284 13 792);
Row (L 246267 855 1416) (L 142839 13 803) (L 142840 13 804) (L 142683 104 762) (L 142956 95 36) (L 142682 13 801);
Row (L 246292 855 1441) (L 143225 13 812) (L 143226 13 813) (L 143067 104 763) (L 143356 95 37) (L 143066 13 810);
Row (L 246317 855 1466) (L 143627 13 821) (L 143628 13 822) (L 143467 104 764) (L 143745 95 38) (L 143466 13 819);
Row (L 246342 855 1491) (L 144014 13 830) (L 144015 13 831) (L 143851 104 765) (L 144158 95 39) (L 143850 13 828);
Row (L 246367 855 1516) (L 144449 13 839) (L 144450 13 840) (L 144284 104 766) (L 144595 95 40) (L 144283 13 837);
Row (L 246392 855 1541) (L 144883 13 848) (L 144884 13 849) (L 144720 104 767) (L 145011 95 41) (L 144719 13 846);
Row (L 246417 855 1566) (L 145291 13 857) (L 145292 13 858) (L 145123 104 768) (L 145405 95 42) (L 145122 13 855);
Row (L 246442 855 1591) (L 145668 13 866) (L 145669 13 867) (L 145512 104 769) (L 145799 95 43) (L 145511 13 864);
Row (L 246492 855 1641) (L 146068 13 875) (L 146069 13 876) (L 145909 104 770) (L 146194 95 44) (L 145908 13 873);
Row (L 246517 856 7) (L 146455 13 884) (L 146456 13 885) (L 146294 104 771) (L 146594 95 45) (L 146293 13 882);
Row (L 246542 856 32) (L 146892 13 893) (L 146893 13 894) (L 146720 104 772) (L 147032 95 46) (L 146719 13 891);
Row (L 246567 856 57) (L 147326 13 902) (L 147327 13 903) (L 147156 104 773) (L 147462 95 47) (L 147155 13 900);
Row (L 246592 856 82) (L 147726 13 911) (L 147728 13 912) (L 147562 104 774) (L 147857 95 48) (L 147561 13 909);
Row (L 246617 856 107) (L 148112 13 920) (L 148113 13 921) (L 147955 104 775) (L 148243 95 49) (L 147954 13 918);
Row (L 246642 856 132) (L 148511 13 929) (L 148512 13 930) (L 148355 104 776) (L 148645 95 50) (L 148354 13 927);
Row (L 246667 856 157) (L 148892 13 938) (L 148893 13 939) (L 148745 104 777) (L 149029 95 51) (L 148744 13 936);
Row (L 246692 856 182) (L 149326 13 947) (L 149327 13 948) (L 149155 104 778) (L 149466 95 52) (L 149153 13 945);
Row (L 246717 856 207) (L 149763 13 956) (L 149764 13 957) (L 149592 104 779) (L 149900 95 53) (L 149591 13 954);
Row (L 246767 856 257) (L 150169 13 965) (L 150170 13 966) (L 150013 104 780) (L 150306 95 54) (L 150012 13 963);
Row (L 246792 856 282) (L 150555 13 974) (L 150556 13 975) (L 150405 104 781) (L 150684 95 55) (L 150404 13 972);
Row (L 246817 856 307) (L 150953 13 983) (L 150954 13 984) (L 150798 104 782) (L 151085 95 56) (L 150797 13 981);
Row (L 246842 856 332) (L 151341 13 992) (L 151342 13 993) (L 151195 104 783) (L 151470 95 57) (L 151194 13 990);
Row (L 246867 856 357) (L 151762 13 1001) (L 151764 13 1002) (L 151590 104 784) (L 151906 95 58) (L 151589 13 999);
Row (L 246892 856 382) (L 152198 13 1010) (L 152199 13 1011) (L 152026 104 785) (L 152344 95 59) (L 152025 13 1008);
Row (L 246917 856 407) (L 152610 13 1020) (L 152611 13 1021) (L 152463 104 786) (L 152746 95 60) (L 152462 13 1018);
Row (L 246942 856 432) (L 153005 13 1029) (L 153006 13 1030) (L 152861 104 787) (L 153142 95 61) (L 152860 13 1027);
Row (L 246967 856 457) (L 153408 13 1040) (L 153409 13 1041) (L 153256 104 788) (L 153542 95 62) (L 153255 13 1038);
Row (L 246992 856 482) (L 153809 13 1049) (L 153810 13 1050) (L 153652 104 789) (L 153938 95 63) (L 153651 13 1047);
Row (L 247042 856 532) (L 154218 13 1058) (L 154219 13 1059) (L 154056 104 790) (L 154345 95 64) (L 154055 13 1056);
Row (L 247067 856 557) (L 154615 13 1067) (L 154616 13 1068) (L 154458 104 791) (L 154750 95 65) (L 154457 13 1065);
Row (L 247092 856 582) (L 155022 13 1076) (L 155023 13 1077) (L 154867 104 792) (L 155153 95 66) (L 154866 13 1074);
Row (L 247117 856 607) (L 155476 13 1085) (L 155477 13 1086) (L 155283 104 793) (L 155609 95 67) (L 155282 13 1083)].

Definition route q:=nth (Z.to_nat q) pins (hd (Row (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) ) pins).
Definition mask := map (fun n=>existsb (Z.eqb (Z.of_nat n)) (map Z.of_nat pages)) (seq 0 857).
Definition memo:=ResultCheck.cache mask.
Definition fieldb b q l:=
 match ArbBus.field b q 1 with
 | Some (Some (Tap k 1 None p n)) => (k =? id l) && Nat.eqb p (ReadZero.page l) && Nat.eqb n (idx l)
 | _=>false end.
Lemma field b q l:fieldb b q l=true -> ArbBus.field b q 1=Some (Some (whole l)).
Proof.
 unfold fieldb. destruct (ArbBus.field _ _ _) as [[[k [|[w|w|]|w] [x|] p n]|]|];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq,!Nat.eqb_eq. intros [[-> ->] ->]. reflexivity.
Qed.
Definition check f n:=let q:=Z.of_nat n in let r:=route q in
 (id (cur r)=?LdOwnerRead.ff q 24) && widthb f (cur r) 4 && widthb f (go r) 1 &&
 test f (fast r) (cur r) 9 && test f (late r) (cur r) 6 && test f (waits r) (cur r) 8 &&
 wiretest f (mm r) (op (go r)) (op (waits r)) &&
 fieldb direct q (fast r) && fieldb queued q (late r) && fieldb device q (mm r).
Definition out:=L 94451 108 234.
Lemma checked : let f:=memo in
 busb f direct && busb f queued && busb f device &&
 drive f out 64 (ExLoadBits.either (ArbBus.expr queued) (ArbBus.expr device)) &&
 forallb (check f) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma direct_ok:ArbBus.valid direct.
Proof. pose proof checked as X. cbv zeta in X. do 4 (apply andb_prop in X;destruct X as [X _]). exact (bus_ok _ _ X). Qed.
Lemma read d st q b l:observed d st -> 0<=q<64 -> ArbBus.valid b -> ArbBus.width b=64 ->
 fieldb b q l=true -> off d st (op l) -> Z.testbit (ArbBus.val st b) q=false.
Proof.
 intros H Q B V F A. rewrite <-Reclaim.extract by lia.
 pose proof (ArbBus.slice d st b q 1 _ H B ltac:(lia) ltac:(lia) ltac:(lia) (field _ _ _ F)) as X.
 unfold StqWrite.cut in X. rewrite X. exact (off_value d st l A).
Qed.
Theorem idle d st q:observed d st -> 0<=q<64 -> NpcDeepLdAg.sent st q=false ->
 Z.testbit (ArbBus.val st direct) q=false /\ Z.testbit (word st 94451) q=false.
Proof.
 intros H Q Y.
 assert (B:0<=NpcDeepLdKeep.state st q<2).
 { unfold NpcDeepLdAg.sent,NpcDeepLdState.busy in Y. rewrite andb_false_iff,!negb_false_iff,!Z.eqb_eq in Y.
   unfold NpcDeepLdKeep.state. lia. }
 pose proof checked as X. cbv zeta in X. destruct (andb_prop _ _ X) as [X1 T]. destruct (andb_prop _ _ X1) as [X2 W]. destruct (andb_prop _ _ X2) as [X3 K]. destruct (andb_prop _ _ X3) as [I J].
 pose proof (proj1 (forallb_forall _ _) T (Z.to_nat q) ltac:(apply in_seq;lia)) as V.
 unfold check in V. rewrite Z2Nat.id in V by lia. cbv zeta in V. destruct (andb_prop _ _ V) as [V0 S]. clear V. rename V0 into V.
 destruct (andb_prop _ _ V) as [V0 R]. clear V. rename V0 into V.
 destruct (andb_prop _ _ V) as [V0 P]. clear V. rename V0 into V.
 destruct (andb_prop _ _ V) as [V0 M]. clear V. rename V0 into V.
 destruct (andb_prop _ _ V) as [V0 G]. clear V. rename V0 into V.
 destruct (andb_prop _ _ V) as [V0 F]. clear V. rename V0 into V.
 destruct (andb_prop _ _ V) as [V0 E]. clear V. rename V0 into V.
 destruct (andb_prop _ _ V) as [V0 D]. clear V. rename V0 into V.
 destruct (andb_prop _ _ V) as [V0 C]. clear V. rename V0 into V.
 apply Z.eqb_eq in V. rename V into A.
 pose proof (status d st H (cur (route q)) (NpcDeepLdKeep.state st q) (width_ok _ _ _ C) ltac:(rewrite A;reflexivity)) as U.
 split.
 - exact (read _ _ _ _ _ H Q direct_ok eq_refl P (low _ _ H _ _ _ 9 _ E B ltac:(lia) U)).
 - pose proof (read _ _ _ _ _ H Q (bus_ok _ _ J) eq_refl R (low _ _ H _ _ _ 6 _ F B ltac:(lia) U)) as Z0.
   pose proof (read _ _ _ _ _ H Q (bus_ok _ _ K) eq_refl S
     (andr _ _ H _ _ _ _ M D (low _ _ H _ _ _ 8 _ G B ltac:(lia) U))) as Z1.
   pose proof (ArbBus.evaluate _ _ _ H (bus_ok _ _ J)) as Y0.
   pose proof (ArbBus.evaluate _ _ _ H (bus_ok _ _ K)) as Y1.
   pose proof (ExLoadBits.drive d st H out 64 _ _ ltac:(lia) (drive_ok _ _ _ _ W)
    (ExLoadBits.disjunction d st 64 _ _ _ _
      (ExLoadBits.from_good d st 64 _ _ Y0) (ExLoadBits.from_good d st 64 _ _ Y1)) q Q) as L0.
   unfold ExLoadBits.test in L0. rewrite Z0,Z1 in L0. exact L0.
Qed.
End NpcDeepLdEligible.
