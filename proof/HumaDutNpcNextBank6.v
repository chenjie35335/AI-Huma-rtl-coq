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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutSeqFetch HumaDutFetchLine.
From Huma Require Import HumaDutSeqCompare.
From Huma Require Import HumaDutSeqBranches HumaDutSeqFault HumaDutReadTree.
From Huma Require Import HumaDutSeqTotal HumaDutUValue.
Import SeqCompare.
From Huma Require Import HumaDutStq HumaDutCsrIrq.
From Huma Require Import HumaDutNpcNextCond HumaDutNpcNextMux.
From Huma Require Import HumaDutArbBus HumaDutExMulMask HumaDutStqWrite HumaDutNpcNextBru.
From Huma Require Import HumaDutNpcNextPacket HumaDutReadZero HumaDutWbRob HumaDutWbRobLine HumaDutWbRobDecode.
From Huma Require Import HumaDutNpcNextPort HumaDutPrfEdge HumaDutRobDoneIndex.
From Huma Require Import HumaDutNpcNextStage.
From Huma Require Import HumaDutNpcNextCapture.
From Huma Require Import HumaDutNpcBankCheck.
Module NpcNextBank6.
Import ArbBus ReadZero NpcNextStage NpcNextCapture.
Definition entries := [
  Entry (Path (L 319397 781 988)
    (Stage (WbRobLine.Path (L 61943 315 42) (L 61944 322 443)) (L 319384 782 152) (L 378327 6 2269) (L 319385 782 435) (L 319386 782 587))
    (Stage (WbRobLine.Path (L 61956 315 175) (L 61957 322 574)) (L 319373 782 736) (L 378324 6 2266) (L 319374 783 6) (L 319375 783 154)))
    (Cat (Cat (Cat (Wire 32 (Tap 319375 32 None 783 154))
    (Wire 6 (Tap 256689 6 None 863 607)))
    (Cat (Cat (Wire 6 (Tap 256713 6 None 863 631))
    (Wire 7 (Tap 256692 7 None 863 610)))
    (Cat (Wire 7 (Tap 256706 7 None 863 624))
    (Wire 1 (Tap 256704 1 None 863 622)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 256691 1 None 863 609))
    (Wire 1 (Tap 256690 1 None 863 608)))
    (Cat (Wire 6 (Tap 256697 6 None 863 615))
    (Wire 3 (Tap 256699 3 None 863 617))))
    (Cat (Cat (Wire 1 (Tap 319367 1 None 297 838))
    (Wire 2 (Tap 319376 2 None 743 297)))
    (Cat (Wire 7 (Tap 256700 7 None 863 618))
    (Wire 32 (Tap 256702 32 None 863 620)))))
    (Cat (Cat (Cat (Wire 7 (Tap 256712 7 None 863 630))
    (Wire 1 (Tap 256711 1 None 863 629)))
    (Cat (Wire 6 (Tap 256715 6 None 863 633))
    (Wire 1 (Tap 256714 1 None 863 632))))
    (Cat (Cat (Wire 7 (Tap 319377 7 None 782 204))
    (Wire 1 (Tap 256696 1 None 863 614)))
    (Cat (Wire 6 (Tap 319378 6 None 619 697))
    (Wire 5 (Tap 256703 5 None 863 621)))))))
    (L 61971 482 2) (L 322219 475 292) (L 319366 784 27) (L 319360 784 205) (L 256693 863 611);
  Entry (Path (L 316160 781 972)
    (Stage (WbRobLine.Path (L 65810 315 58) (L 65811 322 459)) (L 316147 782 136) (L 377384 6 1326) (L 316148 782 419) (L 316149 782 571))
    (Stage (WbRobLine.Path (L 65824 315 191) (L 65825 322 590)) (L 316135 782 720) (L 377379 6 1321) (L 316136 782 867) (L 316137 783 138)))
    (Cat (Cat (Cat (Wire 32 (Tap 316137 32 None 783 138))
    (Wire 6 (Tap 257153 6 None 863 1071)))
    (Cat (Cat (Wire 6 (Tap 257177 6 None 863 1095))
    (Wire 7 (Tap 257156 7 None 863 1074)))
    (Cat (Wire 7 (Tap 257170 7 None 863 1088))
    (Wire 1 (Tap 257168 1 None 863 1086)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 257155 1 None 863 1073))
    (Wire 1 (Tap 257154 1 None 863 1072)))
    (Cat (Wire 6 (Tap 257161 6 None 863 1079))
    (Wire 3 (Tap 257163 3 None 863 1081))))
    (Cat (Cat (Wire 1 (Tap 316130 1 None 297 854))
    (Wire 2 (Tap 316139 2 None 743 329)))
    (Cat (Wire 7 (Tap 257164 7 None 863 1082))
    (Wire 32 (Tap 257166 32 None 863 1084)))))
    (Cat (Cat (Cat (Wire 7 (Tap 257176 7 None 863 1094))
    (Wire 1 (Tap 257175 1 None 863 1093)))
    (Cat (Wire 6 (Tap 257179 6 None 863 1097))
    (Wire 1 (Tap 257178 1 None 863 1096))))
    (Cat (Cat (Wire 7 (Tap 316140 7 None 782 220))
    (Wire 1 (Tap 257160 1 None 863 1078)))
    (Cat (Wire 6 (Tap 316141 6 None 619 809))
    (Wire 5 (Tap 257167 5 None 863 1085)))))))
    (L 65841 482 18) (L 322195 475 295) (L 316129 784 11) (L 316122 784 189) (L 257157 863 1075);
  Entry (Path (L 312808 781 956)
    (Stage (WbRobLine.Path (L 69741 315 74) (L 69742 322 475)) (L 312793 782 120) (L 376367 6 309) (L 312795 782 403) (L 312796 782 555))
    (Stage (WbRobLine.Path (L 69754 315 207) (L 69755 322 606)) (L 312782 782 704) (L 376364 6 306) (L 312783 782 851) (L 312784 783 122)))
    (Cat (Cat (Cat (Wire 32 (Tap 312784 32 None 783 122))
    (Wire 6 (Tap 257617 6 None 864 49)))
    (Cat (Cat (Wire 6 (Tap 257641 6 None 864 73))
    (Wire 7 (Tap 257620 7 None 864 52)))
    (Cat (Wire 7 (Tap 257634 7 None 864 66))
    (Wire 1 (Tap 257632 1 None 864 64)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 257619 1 None 864 51))
    (Wire 1 (Tap 257618 1 None 864 50)))
    (Cat (Wire 6 (Tap 257625 6 None 864 57))
    (Wire 3 (Tap 257627 3 None 864 59))))
    (Cat (Cat (Wire 1 (Tap 312777 1 None 297 870))
    (Wire 2 (Tap 312785 2 None 743 361)))
    (Cat (Wire 7 (Tap 257628 7 None 864 60))
    (Wire 32 (Tap 257630 32 None 864 62)))))
    (Cat (Cat (Cat (Wire 7 (Tap 257640 7 None 864 72))
    (Wire 1 (Tap 257639 1 None 864 71)))
    (Cat (Wire 6 (Tap 257643 6 None 864 75))
    (Wire 1 (Tap 257642 1 None 864 74))))
    (Cat (Cat (Wire 7 (Tap 312787 7 None 782 236))
    (Wire 1 (Tap 257624 1 None 864 56)))
    (Cat (Wire 6 (Tap 312788 6 None 619 921))
    (Wire 5 (Tap 257631 5 None 864 63)))))))
    (L 69770 482 34) (L 322171 475 298) (L 312776 783 303) (L 312769 784 173) (L 257621 864 53);
  Entry (Path (L 309564 781 940)
    (Stage (WbRobLine.Path (L 73649 315 90) (L 73650 322 491)) (L 309550 782 104) (L 375369 5 1600) (L 309551 782 387) (L 309553 782 539))
    (Stage (WbRobLine.Path (L 73661 315 223) (L 73662 322 622)) (L 309540 782 688) (L 375366 5 1597) (L 309541 782 835) (L 309542 783 106)))
    (Cat (Cat (Cat (Wire 32 (Tap 309542 32 None 783 106))
    (Wire 6 (Tap 258081 6 None 864 513)))
    (Cat (Cat (Wire 6 (Tap 258105 6 None 864 537))
    (Wire 7 (Tap 258084 7 None 864 516)))
    (Cat (Wire 7 (Tap 258098 7 None 864 530))
    (Wire 1 (Tap 258096 1 None 864 528)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 258083 1 None 864 515))
    (Wire 1 (Tap 258082 1 None 864 514)))
    (Cat (Wire 6 (Tap 258089 6 None 864 521))
    (Wire 3 (Tap 258091 3 None 864 523))))
    (Cat (Cat (Wire 1 (Tap 309535 1 None 297 886))
    (Wire 2 (Tap 309543 2 None 743 393)))
    (Cat (Wire 7 (Tap 258092 7 None 864 524))
    (Wire 32 (Tap 258094 32 None 864 526)))))
    (Cat (Cat (Cat (Wire 7 (Tap 258104 7 None 864 536))
    (Wire 1 (Tap 258103 1 None 864 535)))
    (Cat (Wire 6 (Tap 258107 6 None 864 539))
    (Wire 1 (Tap 258106 1 None 864 538))))
    (Cat (Cat (Wire 7 (Tap 309544 7 None 782 252))
    (Wire 1 (Tap 258088 1 None 864 520)))
    (Cat (Wire 6 (Tap 309545 6 None 620 27))
    (Wire 5 (Tap 258095 5 None 864 527)))))))
    (L 73675 482 50) (L 322147 475 301) (L 309533 783 287) (L 309527 784 157) (L 258085 864 517);
  Entry (Path (L 306235 781 924)
    (Stage (WbRobLine.Path (L 77479 315 106) (L 77480 322 507)) (L 306223 782 88) (L 374400 5 631) (L 306224 782 371) (L 306225 782 523))
    (Stage (WbRobLine.Path (L 77491 315 239) (L 77492 322 638)) (L 306213 782 672) (L 374397 5 628) (L 306214 782 819) (L 306215 783 90)))
    (Cat (Cat (Cat (Wire 32 (Tap 306215 32 None 783 90))
    (Wire 6 (Tap 258545 6 None 864 977)))
    (Cat (Cat (Wire 6 (Tap 258569 6 None 864 1001))
    (Wire 7 (Tap 258548 7 None 864 980)))
    (Cat (Wire 7 (Tap 258562 7 None 864 994))
    (Wire 1 (Tap 258560 1 None 864 992)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 258547 1 None 864 979))
    (Wire 1 (Tap 258546 1 None 864 978)))
    (Cat (Wire 6 (Tap 258553 6 None 864 985))
    (Wire 3 (Tap 258555 3 None 864 987))))
    (Cat (Cat (Wire 1 (Tap 306208 1 None 297 902))
    (Wire 2 (Tap 306216 2 None 743 425)))
    (Cat (Wire 7 (Tap 258556 7 None 864 988))
    (Wire 32 (Tap 258558 32 None 864 990)))))
    (Cat (Cat (Cat (Wire 7 (Tap 258568 7 None 864 1000))
    (Wire 1 (Tap 258567 1 None 864 999)))
    (Cat (Wire 6 (Tap 258571 6 None 864 1003))
    (Wire 1 (Tap 258570 1 None 864 1002))))
    (Cat (Cat (Wire 7 (Tap 306217 7 None 782 268))
    (Wire 1 (Tap 258552 1 None 864 984)))
    (Cat (Wire 6 (Tap 306218 6 None 620 139))
    (Wire 5 (Tap 258559 5 None 864 991)))))))
    (L 77505 482 66) (L 322123 475 304) (L 306207 783 271) (L 306201 784 141) (L 258549 864 981);
  Entry (Path (L 302980 781 908)
    (Stage (WbRobLine.Path (L 81282 315 122) (L 81283 322 523)) (L 302966 782 72) (L 373389 4 1908) (L 302967 782 355) (L 302969 782 507))
    (Stage (WbRobLine.Path (L 81294 315 255) (L 81295 322 654)) (L 302956 782 656) (L 373386 4 1905) (L 302957 782 803) (L 302958 783 74)))
    (Cat (Cat (Cat (Wire 32 (Tap 302958 32 None 783 74))
    (Wire 6 (Tap 259009 6 None 864 1441)))
    (Cat (Cat (Wire 6 (Tap 259033 6 None 864 1465))
    (Wire 7 (Tap 259012 7 None 864 1444)))
    (Cat (Wire 7 (Tap 259026 7 None 864 1458))
    (Wire 1 (Tap 259024 1 None 864 1456)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 259011 1 None 864 1443))
    (Wire 1 (Tap 259010 1 None 864 1442)))
    (Cat (Wire 6 (Tap 259017 6 None 864 1449))
    (Wire 3 (Tap 259019 3 None 864 1451))))
    (Cat (Cat (Wire 1 (Tap 302951 1 None 297 918))
    (Wire 2 (Tap 302959 2 None 743 457)))
    (Cat (Wire 7 (Tap 259020 7 None 864 1452))
    (Wire 32 (Tap 259022 32 None 864 1454)))))
    (Cat (Cat (Cat (Wire 7 (Tap 259032 7 None 864 1464))
    (Wire 1 (Tap 259031 1 None 864 1463)))
    (Cat (Wire 6 (Tap 259035 6 None 864 1467))
    (Wire 1 (Tap 259034 1 None 864 1466))))
    (Cat (Cat (Wire 7 (Tap 302960 7 None 782 284))
    (Wire 1 (Tap 259016 1 None 864 1448)))
    (Cat (Wire 6 (Tap 302961 6 None 620 251))
    (Wire 5 (Tap 259023 5 None 864 1455)))))))
    (L 81309 482 82) (L 322099 475 307) (L 302950 783 255) (L 302943 784 125) (L 259013 864 1445);
  Entry (Path (L 299716 781 892)
    (Stage (WbRobLine.Path (L 85189 315 138) (L 85190 322 539)) (L 299704 782 56) (L 372441 4 960) (L 299705 782 339) (L 299706 782 491))
    (Stage (WbRobLine.Path (L 85202 315 271) (L 85203 322 670)) (L 299694 782 640) (L 372438 4 957) (L 299695 782 787) (L 299696 783 58)))
    (Cat (Cat (Cat (Wire 32 (Tap 299696 32 None 783 58))
    (Wire 6 (Tap 259473 6 None 865 414)))
    (Cat (Cat (Wire 6 (Tap 259497 6 None 865 438))
    (Wire 7 (Tap 259476 7 None 865 417)))
    (Cat (Wire 7 (Tap 259490 7 None 865 431))
    (Wire 1 (Tap 259488 1 None 865 429)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 259475 1 None 865 416))
    (Wire 1 (Tap 259474 1 None 865 415)))
    (Cat (Wire 6 (Tap 259481 6 None 865 422))
    (Wire 3 (Tap 259483 3 None 865 424))))
    (Cat (Cat (Wire 1 (Tap 299689 1 None 297 934))
    (Wire 2 (Tap 299697 2 None 743 489)))
    (Cat (Wire 7 (Tap 259484 7 None 865 425))
    (Wire 32 (Tap 259486 32 None 865 427)))))
    (Cat (Cat (Cat (Wire 7 (Tap 259496 7 None 865 437))
    (Wire 1 (Tap 259495 1 None 865 436)))
    (Cat (Wire 6 (Tap 259499 6 None 865 440))
    (Wire 1 (Tap 259498 1 None 865 439))))
    (Cat (Cat (Wire 7 (Tap 299698 7 None 782 300))
    (Wire 1 (Tap 259480 1 None 865 421)))
    (Cat (Wire 6 (Tap 299699 6 None 620 363))
    (Wire 5 (Tap 259487 5 None 865 428)))))))
    (L 85217 482 98) (L 322074 475 310) (L 299688 783 239) (L 299682 784 109) (L 259477 865 418);
  Entry (Path (L 296372 781 876)
    (Stage (WbRobLine.Path (L 89089 315 154) (L 89090 322 555)) (L 296359 782 40) (L 371428 3 2256) (L 296360 782 323) (L 296361 782 475))
    (Stage (WbRobLine.Path (L 89102 315 287) (L 89103 322 686)) (L 296348 782 624) (L 371424 3 2252) (L 296349 782 771) (L 296350 783 42)))
    (Cat (Cat (Cat (Wire 32 (Tap 296350 32 None 783 42))
    (Wire 6 (Tap 259937 6 None 865 878)))
    (Cat (Cat (Wire 6 (Tap 259961 6 None 865 902))
    (Wire 7 (Tap 259940 7 None 865 881)))
    (Cat (Wire 7 (Tap 259954 7 None 865 895))
    (Wire 1 (Tap 259952 1 None 865 893)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 259939 1 None 865 880))
    (Wire 1 (Tap 259938 1 None 865 879)))
    (Cat (Wire 6 (Tap 259945 6 None 865 886))
    (Wire 3 (Tap 259947 3 None 865 888))))
    (Cat (Cat (Wire 1 (Tap 296343 1 None 297 950))
    (Wire 2 (Tap 296351 2 None 743 521)))
    (Cat (Wire 7 (Tap 259948 7 None 865 889))
    (Wire 32 (Tap 259950 32 None 865 891)))))
    (Cat (Cat (Cat (Wire 7 (Tap 259960 7 None 865 901))
    (Wire 1 (Tap 259959 1 None 865 900)))
    (Cat (Wire 6 (Tap 259963 6 None 865 904))
    (Wire 1 (Tap 259962 1 None 865 903))))
    (Cat (Cat (Wire 7 (Tap 296353 7 None 782 316))
    (Wire 1 (Tap 259944 1 None 865 885)))
    (Cat (Wire 6 (Tap 296354 6 None 620 475))
    (Wire 5 (Tap 259951 5 None 865 892)))))))
    (L 89117 482 114) (L 322050 475 313) (L 296342 783 223) (L 296335 784 93) (L 259941 865 882);
  Entry (Path (L 319190 781 987)
    (Stage (WbRobLine.Path (L 62183 315 43) (L 62184 322 444)) (L 319177 782 151) (L 378273 6 2215) (L 319178 782 434) (L 319179 782 586))
    (Stage (WbRobLine.Path (L 62195 315 176) (L 62196 322 575)) (L 319165 782 735) (L 378269 6 2211) (L 319166 783 5) (L 319167 783 153)))
    (Cat (Cat (Cat (Wire 32 (Tap 319167 32 None 783 153))
    (Wire 6 (Tap 256718 6 None 863 636)))
    (Cat (Cat (Wire 6 (Tap 256742 6 None 863 660))
    (Wire 7 (Tap 256721 7 None 863 639)))
    (Cat (Wire 7 (Tap 256735 7 None 863 653))
    (Wire 1 (Tap 256733 1 None 863 651)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 256720 1 None 863 638))
    (Wire 1 (Tap 256719 1 None 863 637)))
    (Cat (Wire 6 (Tap 256726 6 None 863 644))
    (Wire 3 (Tap 256728 3 None 863 646))))
    (Cat (Cat (Wire 1 (Tap 319160 1 None 297 839))
    (Wire 2 (Tap 319168 2 None 743 299)))
    (Cat (Wire 7 (Tap 256729 7 None 863 647))
    (Wire 32 (Tap 256731 32 None 863 649)))))
    (Cat (Cat (Cat (Wire 7 (Tap 256741 7 None 863 659))
    (Wire 1 (Tap 256740 1 None 863 658)))
    (Cat (Wire 6 (Tap 256744 6 None 863 662))
    (Wire 1 (Tap 256743 1 None 863 661))))
    (Cat (Cat (Wire 7 (Tap 319171 7 None 782 205))
    (Wire 1 (Tap 256725 1 None 863 643)))
    (Cat (Wire 6 (Tap 319172 6 None 619 704))
    (Wire 5 (Tap 256732 5 None 863 650)))))))
    (L 62211 482 3) (L 322219 475 292) (L 319159 784 26) (L 319152 784 204) (L 256722 863 640);
  Entry (Path (L 315954 781 971)
    (Stage (WbRobLine.Path (L 66063 315 59) (L 66064 322 460)) (L 315941 782 135) (L 377317 6 1259) (L 315942 782 418) (L 315943 782 570))
    (Stage (WbRobLine.Path (L 66076 315 192) (L 66077 322 591)) (L 315930 782 719) (L 377313 6 1255) (L 315931 782 866) (L 315932 783 137)))
    (Cat (Cat (Cat (Wire 32 (Tap 315932 32 None 783 137))
    (Wire 6 (Tap 257182 6 None 863 1100)))
    (Cat (Cat (Wire 6 (Tap 257206 6 None 863 1124))
    (Wire 7 (Tap 257185 7 None 863 1103)))
    (Cat (Wire 7 (Tap 257199 7 None 863 1117))
    (Wire 1 (Tap 257197 1 None 863 1115)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 257184 1 None 863 1102))
    (Wire 1 (Tap 257183 1 None 863 1101)))
    (Cat (Wire 6 (Tap 257190 6 None 863 1108))
    (Wire 3 (Tap 257192 3 None 863 1110))))
    (Cat (Cat (Wire 1 (Tap 315924 1 None 297 855))
    (Wire 2 (Tap 315933 2 None 743 331)))
    (Cat (Wire 7 (Tap 257193 7 None 863 1111))
    (Wire 32 (Tap 257195 32 None 863 1113)))))
    (Cat (Cat (Cat (Wire 7 (Tap 257205 7 None 863 1123))
    (Wire 1 (Tap 257204 1 None 863 1122)))
    (Cat (Wire 6 (Tap 257208 6 None 863 1126))
    (Wire 1 (Tap 257207 1 None 863 1125))))
    (Cat (Cat (Wire 7 (Tap 315934 7 None 782 221))
    (Wire 1 (Tap 257189 1 None 863 1107)))
    (Cat (Wire 6 (Tap 315936 6 None 619 816))
    (Wire 5 (Tap 257196 5 None 863 1114)))))))
    (L 66091 482 19) (L 322195 475 295) (L 315923 784 10) (L 315916 784 188) (L 257186 863 1104);
  Entry (Path (L 312598 781 955)
    (Stage (WbRobLine.Path (L 69987 315 75) (L 69988 322 476)) (L 312586 782 119) (L 376308 6 250) (L 312587 782 402) (L 312588 782 554))
    (Stage (WbRobLine.Path (L 70000 315 208) (L 70001 322 607)) (L 312574 782 703) (L 376305 6 247) (L 312577 782 850) (L 312578 783 121)))
    (Cat (Cat (Cat (Wire 32 (Tap 312578 32 None 783 121))
    (Wire 6 (Tap 257646 6 None 864 78)))
    (Cat (Cat (Wire 6 (Tap 257670 6 None 864 102))
    (Wire 7 (Tap 257649 7 None 864 81)))
    (Cat (Wire 7 (Tap 257663 7 None 864 95))
    (Wire 1 (Tap 257661 1 None 864 93)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 257648 1 None 864 80))
    (Wire 1 (Tap 257647 1 None 864 79)))
    (Cat (Wire 6 (Tap 257654 6 None 864 86))
    (Wire 3 (Tap 257656 3 None 864 88))))
    (Cat (Cat (Wire 1 (Tap 312568 1 None 297 871))
    (Wire 2 (Tap 312579 2 None 743 363)))
    (Cat (Wire 7 (Tap 257657 7 None 864 89))
    (Wire 32 (Tap 257659 32 None 864 91)))))
    (Cat (Cat (Cat (Wire 7 (Tap 257669 7 None 864 101))
    (Wire 1 (Tap 257668 1 None 864 100)))
    (Cat (Wire 6 (Tap 257672 6 None 864 104))
    (Wire 1 (Tap 257671 1 None 864 103))))
    (Cat (Cat (Wire 7 (Tap 312580 7 None 782 237))
    (Wire 1 (Tap 257653 1 None 864 85)))
    (Cat (Wire 6 (Tap 312581 6 None 619 928))
    (Wire 5 (Tap 257660 5 None 864 92)))))))
    (L 70016 482 35) (L 322171 475 298) (L 312567 783 302) (L 312561 784 172) (L 257650 864 82);
  Entry (Path (L 309352 781 939)
    (Stage (WbRobLine.Path (L 73892 315 91) (L 73893 322 492)) (L 309338 782 103) (L 375301 5 1532) (L 309339 782 386) (L 309340 782 538))
    (Stage (WbRobLine.Path (L 73904 315 224) (L 73905 322 623)) (L 309327 782 687) (L 375298 5 1529) (L 309328 782 834) (L 309329 783 105)))
    (Cat (Cat (Cat (Wire 32 (Tap 309329 32 None 783 105))
    (Wire 6 (Tap 258110 6 None 864 542)))
    (Cat (Cat (Wire 6 (Tap 258134 6 None 864 566))
    (Wire 7 (Tap 258113 7 None 864 545)))
    (Cat (Wire 7 (Tap 258127 7 None 864 559))
    (Wire 1 (Tap 258125 1 None 864 557)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 258112 1 None 864 544))
    (Wire 1 (Tap 258111 1 None 864 543)))
    (Cat (Wire 6 (Tap 258118 6 None 864 550))
    (Wire 3 (Tap 258120 3 None 864 552))))
    (Cat (Cat (Wire 1 (Tap 309322 1 None 297 887))
    (Wire 2 (Tap 309330 2 None 743 395)))
    (Cat (Wire 7 (Tap 258121 7 None 864 553))
    (Wire 32 (Tap 258123 32 None 864 555)))))
    (Cat (Cat (Cat (Wire 7 (Tap 258133 7 None 864 565))
    (Wire 1 (Tap 258132 1 None 864 564)))
    (Cat (Wire 6 (Tap 258136 6 None 864 568))
    (Wire 1 (Tap 258135 1 None 864 567))))
    (Cat (Cat (Wire 7 (Tap 309331 7 None 782 253))
    (Wire 1 (Tap 258117 1 None 864 549)))
    (Cat (Wire 6 (Tap 309332 6 None 620 34))
    (Wire 5 (Tap 258124 5 None 864 556)))))))
    (L 73919 482 51) (L 322147 475 301) (L 309321 783 286) (L 309315 784 156) (L 258114 864 546);
  Entry (Path (L 306046 781 923)
    (Stage (WbRobLine.Path (L 77711 315 107) (L 77712 322 508)) (L 306034 782 87) (L 374345 5 576) (L 306035 782 370) (L 306036 782 522))
    (Stage (WbRobLine.Path (L 77724 315 240) (L 77725 322 639)) (L 306024 782 671) (L 374342 5 573) (L 306025 782 818) (L 306026 783 89)))
    (Cat (Cat (Cat (Wire 32 (Tap 306026 32 None 783 89))
    (Wire 6 (Tap 258574 6 None 864 1006)))
    (Cat (Cat (Wire 6 (Tap 258598 6 None 864 1030))
    (Wire 7 (Tap 258577 7 None 864 1009)))
    (Cat (Wire 7 (Tap 258591 7 None 864 1023))
    (Wire 1 (Tap 258589 1 None 864 1021)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 258576 1 None 864 1008))
    (Wire 1 (Tap 258575 1 None 864 1007)))
    (Cat (Wire 6 (Tap 258582 6 None 864 1014))
    (Wire 3 (Tap 258584 3 None 864 1016))))
    (Cat (Cat (Wire 1 (Tap 306019 1 None 297 903))
    (Wire 2 (Tap 306027 2 None 743 427)))
    (Cat (Wire 7 (Tap 258585 7 None 864 1017))
    (Wire 32 (Tap 258587 32 None 864 1019)))))
    (Cat (Cat (Cat (Wire 7 (Tap 258597 7 None 864 1029))
    (Wire 1 (Tap 258596 1 None 864 1028)))
    (Cat (Wire 6 (Tap 258600 6 None 864 1032))
    (Wire 1 (Tap 258599 1 None 864 1031))))
    (Cat (Cat (Wire 7 (Tap 306028 7 None 782 269))
    (Wire 1 (Tap 258581 1 None 864 1013)))
    (Cat (Wire 6 (Tap 306029 6 None 620 146))
    (Wire 5 (Tap 258588 5 None 864 1020)))))))
    (L 77739 482 67) (L 322123 475 304) (L 306018 783 270) (L 306012 784 140) (L 258578 864 1010);
  Entry (Path (L 302767 781 907)
    (Stage (WbRobLine.Path (L 81526 315 123) (L 81527 322 524)) (L 302754 782 71) (L 373320 4 1839) (L 302755 782 354) (L 302756 782 506))
    (Stage (WbRobLine.Path (L 81538 315 256) (L 81539 322 655)) (L 302743 782 655) (L 373317 4 1836) (L 302744 782 802) (L 302745 783 73)))
    (Cat (Cat (Cat (Wire 32 (Tap 302745 32 None 783 73))
    (Wire 6 (Tap 259038 6 None 864 1470)))
    (Cat (Cat (Wire 6 (Tap 259062 6 None 865 3))
    (Wire 7 (Tap 259041 7 None 864 1473)))
    (Cat (Wire 7 (Tap 259055 7 None 864 1487))
    (Wire 1 (Tap 259053 1 None 864 1485)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 259040 1 None 864 1472))
    (Wire 1 (Tap 259039 1 None 864 1471)))
    (Cat (Wire 6 (Tap 259046 6 None 864 1478))
    (Wire 3 (Tap 259048 3 None 864 1480))))
    (Cat (Cat (Wire 1 (Tap 302737 1 None 297 919))
    (Wire 2 (Tap 302746 2 None 743 459)))
    (Cat (Wire 7 (Tap 259049 7 None 864 1481))
    (Wire 32 (Tap 259051 32 None 864 1483)))))
    (Cat (Cat (Cat (Wire 7 (Tap 259061 7 None 865 2))
    (Wire 1 (Tap 259060 1 None 865 1)))
    (Cat (Wire 6 (Tap 259064 6 None 865 5))
    (Wire 1 (Tap 259063 1 None 865 4))))
    (Cat (Cat (Wire 7 (Tap 302747 7 None 782 285))
    (Wire 1 (Tap 259045 1 None 864 1477)))
    (Cat (Wire 6 (Tap 302748 6 None 620 258))
    (Wire 5 (Tap 259052 5 None 864 1484)))))))
    (L 81553 482 83) (L 322099 475 307) (L 302736 783 254) (L 302729 784 124) (L 259042 864 1474);
  Entry (Path (L 299521 781 891)
    (Stage (WbRobLine.Path (L 85433 315 139) (L 85434 322 540)) (L 299507 782 55) (L 372380 4 899) (L 299508 782 338) (L 299509 782 490))
    (Stage (WbRobLine.Path (L 85445 315 272) (L 85446 322 671)) (L 299496 782 639) (L 372376 4 895) (L 299497 782 786) (L 299498 783 57)))
    (Cat (Cat (Cat (Wire 32 (Tap 299498 32 None 783 57))
    (Wire 6 (Tap 259502 6 None 865 443)))
    (Cat (Cat (Wire 6 (Tap 259526 6 None 865 467))
    (Wire 7 (Tap 259505 7 None 865 446)))
    (Cat (Wire 7 (Tap 259519 7 None 865 460))
    (Wire 1 (Tap 259517 1 None 865 458)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 259504 1 None 865 445))
    (Wire 1 (Tap 259503 1 None 865 444)))
    (Cat (Wire 6 (Tap 259510 6 None 865 451))
    (Wire 3 (Tap 259512 3 None 865 453))))
    (Cat (Cat (Wire 1 (Tap 299491 1 None 297 935))
    (Wire 2 (Tap 299499 2 None 743 491)))
    (Cat (Wire 7 (Tap 259513 7 None 865 454))
    (Wire 32 (Tap 259515 32 None 865 456)))))
    (Cat (Cat (Cat (Wire 7 (Tap 259525 7 None 865 466))
    (Wire 1 (Tap 259524 1 None 865 465)))
    (Cat (Wire 6 (Tap 259528 6 None 865 469))
    (Wire 1 (Tap 259527 1 None 865 468))))
    (Cat (Cat (Wire 7 (Tap 299500 7 None 782 301))
    (Wire 1 (Tap 259509 1 None 865 450)))
    (Cat (Wire 6 (Tap 299502 6 None 620 370))
    (Wire 5 (Tap 259516 5 None 865 457)))))))
    (L 85461 482 99) (L 322074 475 310) (L 299489 783 238) (L 299483 784 108) (L 259506 865 447);
  Entry (Path (L 296162 781 875)
    (Stage (WbRobLine.Path (L 89334 315 155) (L 89335 322 556)) (L 296150 782 39) (L 371369 3 2197) (L 296151 782 322) (L 296152 782 474))
    (Stage (WbRobLine.Path (L 89347 315 288) (L 89348 322 687)) (L 296140 782 623) (L 371366 3 2194) (L 296141 782 770) (L 296142 783 41)))
    (Cat (Cat (Cat (Wire 32 (Tap 296142 32 None 783 41))
    (Wire 6 (Tap 259966 6 None 865 907)))
    (Cat (Cat (Wire 6 (Tap 259990 6 None 865 931))
    (Wire 7 (Tap 259969 7 None 865 910)))
    (Cat (Wire 7 (Tap 259983 7 None 865 924))
    (Wire 1 (Tap 259981 1 None 865 922)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 259968 1 None 865 909))
    (Wire 1 (Tap 259967 1 None 865 908)))
    (Cat (Wire 6 (Tap 259974 6 None 865 915))
    (Wire 3 (Tap 259976 3 None 865 917))))
    (Cat (Cat (Wire 1 (Tap 296135 1 None 297 951))
    (Wire 2 (Tap 296143 2 None 743 523)))
    (Cat (Wire 7 (Tap 259977 7 None 865 918))
    (Wire 32 (Tap 259979 32 None 865 920)))))
    (Cat (Cat (Cat (Wire 7 (Tap 259989 7 None 865 930))
    (Wire 1 (Tap 259988 1 None 865 929)))
    (Cat (Wire 6 (Tap 259992 6 None 865 933))
    (Wire 1 (Tap 259991 1 None 865 932))))
    (Cat (Cat (Wire 7 (Tap 296144 7 None 782 317))
    (Wire 1 (Tap 259973 1 None 865 914)))
    (Cat (Wire 6 (Tap 296145 6 None 620 482))
    (Wire 5 (Tap 259980 5 None 865 921)))))))
    (L 89361 482 115) (L 322050 475 313) (L 296134 783 222) (L 296128 784 92) (L 259970 865 911)].
Lemma checked : Forall2 valid (seq 96 16) entries.
Proof. apply (NpcBankCheck.cert [
    false;false;false;true;true;true;true;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;true;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;true;false;false;false;false;
    false;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;true;false;false;false;false;
    false;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;true;true;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;true;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;true;true;true;
    true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true;
    true;true]).
  vm_compute. reflexivity.
Qed.
End NpcNextBank6.
