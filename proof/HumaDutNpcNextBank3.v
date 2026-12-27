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
Module NpcNextBank3.
Import ArbBus ReadZero NpcNextStage NpcNextCapture.
Definition entries := [
  Entry (Path (L 320649 781 994)
    (Stage (WbRobLine.Path (L 60497 315 36) (L 60498 322 437)) (L 320637 782 158) (L 378704 7 358) (L 320638 782 441) (L 320639 782 593))
    (Stage (WbRobLine.Path (L 60509 315 169) (L 60510 322 568)) (L 320626 782 742) (L 378700 7 354) (L 320627 783 12) (L 320628 783 160)))
    (Cat (Cat (Cat (Wire 32 (Tap 320628 32 None 783 160))
    (Wire 6 (Tap 256950 6 None 863 868)))
    (Cat (Cat (Wire 6 (Tap 256974 6 None 863 892))
    (Wire 7 (Tap 256953 7 None 863 871)))
    (Cat (Wire 7 (Tap 256967 7 None 863 885))
    (Wire 1 (Tap 256965 1 None 863 883)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 256952 1 None 863 870))
    (Wire 1 (Tap 256951 1 None 863 869)))
    (Cat (Wire 6 (Tap 256958 6 None 863 876))
    (Wire 3 (Tap 256960 3 None 863 878))))
    (Cat (Cat (Wire 1 (Tap 320620 1 None 297 832))
    (Wire 2 (Tap 320630 2 None 743 285)))
    (Cat (Wire 7 (Tap 256961 7 None 863 879))
    (Wire 32 (Tap 256963 32 None 863 881)))))
    (Cat (Cat (Cat (Wire 7 (Tap 256973 7 None 863 891))
    (Wire 1 (Tap 256972 1 None 863 890)))
    (Cat (Wire 6 (Tap 256976 6 None 863 894))
    (Wire 1 (Tap 256975 1 None 863 893))))
    (Cat (Cat (Wire 7 (Tap 320631 7 None 782 198))
    (Wire 1 (Tap 256957 1 None 863 875)))
    (Cat (Wire 6 (Tap 320632 6 None 619 655))
    (Wire 5 (Tap 256964 5 None 863 882)))))))
    (L 60524 481 936) (L 322219 475 292) (L 320619 784 33) (L 320612 784 211) (L 256954 863 872);
  Entry (Path (L 317340 781 978)
    (Stage (WbRobLine.Path (L 64357 315 52) (L 64358 322 453)) (L 317328 782 142) (L 377750 6 1692) (L 317329 782 425) (L 317330 782 577))
    (Stage (WbRobLine.Path (L 64370 315 185) (L 64371 322 584)) (L 317318 782 726) (L 377747 6 1689) (L 317319 782 873) (L 317320 783 144)))
    (Cat (Cat (Cat (Wire 32 (Tap 317320 32 None 783 144))
    (Wire 6 (Tap 257414 6 None 863 1332)))
    (Cat (Cat (Wire 6 (Tap 257438 6 None 863 1356))
    (Wire 7 (Tap 257417 7 None 863 1335)))
    (Cat (Wire 7 (Tap 257431 7 None 863 1349))
    (Wire 1 (Tap 257429 1 None 863 1347)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 257416 1 None 863 1334))
    (Wire 1 (Tap 257415 1 None 863 1333)))
    (Cat (Wire 6 (Tap 257422 6 None 863 1340))
    (Wire 3 (Tap 257424 3 None 863 1342))))
    (Cat (Cat (Wire 1 (Tap 317313 1 None 297 848))
    (Wire 2 (Tap 317321 2 None 743 317)))
    (Cat (Wire 7 (Tap 257425 7 None 863 1343))
    (Wire 32 (Tap 257427 32 None 863 1345)))))
    (Cat (Cat (Cat (Wire 7 (Tap 257437 7 None 863 1355))
    (Wire 1 (Tap 257436 1 None 863 1354)))
    (Cat (Wire 6 (Tap 257440 6 None 863 1358))
    (Wire 1 (Tap 257439 1 None 863 1357))))
    (Cat (Cat (Wire 7 (Tap 317322 7 None 782 214))
    (Wire 1 (Tap 257421 1 None 863 1339)))
    (Cat (Wire 6 (Tap 317323 6 None 619 767))
    (Wire 5 (Tap 257428 5 None 863 1346)))))))
    (L 64386 482 12) (L 322195 475 295) (L 317312 784 17) (L 317306 784 195) (L 257418 863 1336);
  Entry (Path (L 314065 781 962)
    (Stage (WbRobLine.Path (L 68268 315 68) (L 68269 322 469)) (L 314052 782 126) (L 376717 6 659) (L 314053 782 409) (L 314054 782 561))
    (Stage (WbRobLine.Path (L 68281 315 201) (L 68282 322 600)) (L 314040 782 710) (L 376713 6 655) (L 314041 782 857) (L 314042 783 128)))
    (Cat (Cat (Cat (Wire 32 (Tap 314042 32 None 783 128))
    (Wire 6 (Tap 257878 6 None 864 310)))
    (Cat (Cat (Wire 6 (Tap 257902 6 None 864 334))
    (Wire 7 (Tap 257881 7 None 864 313)))
    (Cat (Wire 7 (Tap 257895 7 None 864 327))
    (Wire 1 (Tap 257893 1 None 864 325)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 257880 1 None 864 312))
    (Wire 1 (Tap 257879 1 None 864 311)))
    (Cat (Wire 6 (Tap 257886 6 None 864 318))
    (Wire 3 (Tap 257888 3 None 864 320))))
    (Cat (Cat (Wire 1 (Tap 314035 1 None 297 864))
    (Wire 2 (Tap 314044 2 None 743 349)))
    (Cat (Wire 7 (Tap 257889 7 None 864 321))
    (Wire 32 (Tap 257891 32 None 864 323)))))
    (Cat (Cat (Cat (Wire 7 (Tap 257901 7 None 864 333))
    (Wire 1 (Tap 257900 1 None 864 332)))
    (Cat (Wire 6 (Tap 257904 6 None 864 336))
    (Wire 1 (Tap 257903 1 None 864 335))))
    (Cat (Cat (Wire 7 (Tap 314045 7 None 782 230))
    (Wire 1 (Tap 257885 1 None 864 317)))
    (Cat (Wire 6 (Tap 314046 6 None 619 879))
    (Wire 5 (Tap 257892 5 None 864 324)))))))
    (L 68296 482 28) (L 322171 475 298) (L 314033 784 1) (L 314027 784 179) (L 257882 864 314);
  Entry (Path (L 310793 781 946)
    (Stage (WbRobLine.Path (L 72199 315 84) (L 72200 322 485)) (L 310780 782 110) (L 375766 5 1997) (L 310782 782 393) (L 310783 782 545))
    (Stage (WbRobLine.Path (L 72212 315 217) (L 72213 322 616)) (L 310770 782 694) (L 375763 5 1994) (L 310771 782 841) (L 310772 783 112)))
    (Cat (Cat (Cat (Wire 32 (Tap 310772 32 None 783 112))
    (Wire 6 (Tap 258342 6 None 864 774)))
    (Cat (Cat (Wire 6 (Tap 258366 6 None 864 798))
    (Wire 7 (Tap 258345 7 None 864 777)))
    (Cat (Wire 7 (Tap 258359 7 None 864 791))
    (Wire 1 (Tap 258357 1 None 864 789)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 258344 1 None 864 776))
    (Wire 1 (Tap 258343 1 None 864 775)))
    (Cat (Wire 6 (Tap 258350 6 None 864 782))
    (Wire 3 (Tap 258352 3 None 864 784))))
    (Cat (Cat (Wire 1 (Tap 310765 1 None 297 880))
    (Wire 2 (Tap 310773 2 None 743 381)))
    (Cat (Wire 7 (Tap 258353 7 None 864 785))
    (Wire 32 (Tap 258355 32 None 864 787)))))
    (Cat (Cat (Cat (Wire 7 (Tap 258365 7 None 864 797))
    (Wire 1 (Tap 258364 1 None 864 796)))
    (Cat (Wire 6 (Tap 258368 6 None 864 800))
    (Wire 1 (Tap 258367 1 None 864 799))))
    (Cat (Cat (Wire 7 (Tap 310774 7 None 782 246))
    (Wire 1 (Tap 258349 1 None 864 781)))
    (Cat (Wire 6 (Tap 310775 6 None 619 991))
    (Wire 5 (Tap 258356 5 None 864 788)))))))
    (L 72228 482 44) (L 322147 475 301) (L 310764 783 293) (L 310758 784 163) (L 258346 864 778);
  Entry (Path (L 307471 781 930)
    (Stage (WbRobLine.Path (L 76070 315 100) (L 76071 322 501)) (L 307457 782 94) (L 374756 5 987) (L 307458 782 377) (L 307460 782 529))
    (Stage (WbRobLine.Path (L 76083 315 233) (L 76084 322 632)) (L 307446 782 678) (L 374753 5 984) (L 307447 782 825) (L 307449 783 96)))
    (Cat (Cat (Cat (Wire 32 (Tap 307449 32 None 783 96))
    (Wire 6 (Tap 258806 6 None 864 1238)))
    (Cat (Cat (Wire 6 (Tap 258830 6 None 864 1262))
    (Wire 7 (Tap 258809 7 None 864 1241)))
    (Cat (Wire 7 (Tap 258823 7 None 864 1255))
    (Wire 1 (Tap 258821 1 None 864 1253)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 258808 1 None 864 1240))
    (Wire 1 (Tap 258807 1 None 864 1239)))
    (Cat (Wire 6 (Tap 258814 6 None 864 1246))
    (Wire 3 (Tap 258816 3 None 864 1248))))
    (Cat (Cat (Wire 1 (Tap 307441 1 None 297 896))
    (Wire 2 (Tap 307450 2 None 743 413)))
    (Cat (Wire 7 (Tap 258817 7 None 864 1249))
    (Wire 32 (Tap 258819 32 None 864 1251)))))
    (Cat (Cat (Cat (Wire 7 (Tap 258829 7 None 864 1261))
    (Wire 1 (Tap 258828 1 None 864 1260)))
    (Cat (Wire 6 (Tap 258832 6 None 864 1264))
    (Wire 1 (Tap 258831 1 None 864 1263))))
    (Cat (Cat (Wire 7 (Tap 307451 7 None 782 262))
    (Wire 1 (Tap 258813 1 None 864 1245)))
    (Cat (Wire 6 (Tap 307452 6 None 620 97))
    (Wire 5 (Tap 258820 5 None 864 1252)))))))
    (L 76098 482 60) (L 322123 475 304) (L 307440 783 277) (L 307433 784 147) (L 258810 864 1242);
  Entry (Path (L 304236 781 914)
    (Stage (WbRobLine.Path (L 79829 315 116) (L 79830 322 517)) (L 304222 782 78) (L 373769 5 0) (L 304223 782 361) (L 304224 782 513))
    (Stage (WbRobLine.Path (L 79842 315 249) (L 79843 322 648)) (L 304211 782 662) (L 373765 4 2284) (L 304212 782 809) (L 304213 783 80)))
    (Cat (Cat (Cat (Wire 32 (Tap 304213 32 None 783 80))
    (Wire 6 (Tap 259270 6 None 865 211)))
    (Cat (Cat (Wire 6 (Tap 259294 6 None 865 235))
    (Wire 7 (Tap 259273 7 None 865 214)))
    (Cat (Wire 7 (Tap 259287 7 None 865 228))
    (Wire 1 (Tap 259285 1 None 865 226)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 259272 1 None 865 213))
    (Wire 1 (Tap 259271 1 None 865 212)))
    (Cat (Wire 6 (Tap 259278 6 None 865 219))
    (Wire 3 (Tap 259280 3 None 865 221))))
    (Cat (Cat (Wire 1 (Tap 304205 1 None 297 912))
    (Wire 2 (Tap 304214 2 None 743 445)))
    (Cat (Wire 7 (Tap 259281 7 None 865 222))
    (Wire 32 (Tap 259283 32 None 865 224)))))
    (Cat (Cat (Cat (Wire 7 (Tap 259293 7 None 865 234))
    (Wire 1 (Tap 259292 1 None 865 233)))
    (Cat (Wire 6 (Tap 259296 6 None 865 237))
    (Wire 1 (Tap 259295 1 None 865 236))))
    (Cat (Cat (Wire 7 (Tap 304215 7 None 782 278))
    (Wire 1 (Tap 259277 1 None 865 218)))
    (Cat (Wire 6 (Tap 304216 6 None 620 209))
    (Wire 5 (Tap 259284 5 None 865 225)))))))
    (L 79858 482 76) (L 322099 475 307) (L 304204 783 261) (L 304197 784 131) (L 259274 865 215);
  Entry (Path (L 300895 781 898)
    (Stage (WbRobLine.Path (L 83719 315 132) (L 83720 322 533)) (L 300879 782 62) (L 372801 4 1320) (L 300880 782 345) (L 300881 782 497))
    (Stage (WbRobLine.Path (L 83732 315 265) (L 83733 322 664)) (L 300869 782 646) (L 372798 4 1317) (L 300870 782 793) (L 300871 783 64)))
    (Cat (Cat (Cat (Wire 32 (Tap 300871 32 None 783 64))
    (Wire 6 (Tap 259734 6 None 865 675)))
    (Cat (Cat (Wire 6 (Tap 259758 6 None 865 699))
    (Wire 7 (Tap 259737 7 None 865 678)))
    (Cat (Wire 7 (Tap 259751 7 None 865 692))
    (Wire 1 (Tap 259749 1 None 865 690)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 259736 1 None 865 677))
    (Wire 1 (Tap 259735 1 None 865 676)))
    (Cat (Wire 6 (Tap 259742 6 None 865 683))
    (Wire 3 (Tap 259744 3 None 865 685))))
    (Cat (Cat (Wire 1 (Tap 300864 1 None 297 928))
    (Wire 2 (Tap 300872 2 None 743 477)))
    (Cat (Wire 7 (Tap 259745 7 None 865 686))
    (Wire 32 (Tap 259747 32 None 865 688)))))
    (Cat (Cat (Cat (Wire 7 (Tap 259757 7 None 865 698))
    (Wire 1 (Tap 259756 1 None 865 697)))
    (Cat (Wire 6 (Tap 259760 6 None 865 701))
    (Wire 1 (Tap 259759 1 None 865 700))))
    (Cat (Cat (Wire 7 (Tap 300873 7 None 782 294))
    (Wire 1 (Tap 259741 1 None 865 682)))
    (Cat (Wire 6 (Tap 300874 6 None 620 321))
    (Wire 5 (Tap 259748 5 None 865 689)))))))
    (L 83746 482 92) (L 322074 475 310) (L 300863 783 245) (L 300857 784 115) (L 259738 865 679);
  Entry (Path (L 297633 781 882)
    (Stage (WbRobLine.Path (L 87626 315 148) (L 87627 322 549)) (L 297620 782 46) (L 371783 4 302) (L 297621 782 329) (L 297622 782 481))
    (Stage (WbRobLine.Path (L 87639 315 281) (L 87640 322 680)) (L 297610 782 630) (L 371780 4 299) (L 297611 782 777) (L 297612 783 48)))
    (Cat (Cat (Cat (Wire 32 (Tap 297612 32 None 783 48))
    (Wire 6 (Tap 260198 6 None 865 1139)))
    (Cat (Cat (Wire 6 (Tap 260222 6 None 865 1163))
    (Wire 7 (Tap 260201 7 None 865 1142)))
    (Cat (Wire 7 (Tap 260215 7 None 865 1156))
    (Wire 1 (Tap 260213 1 None 865 1154)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 260200 1 None 865 1141))
    (Wire 1 (Tap 260199 1 None 865 1140)))
    (Cat (Wire 6 (Tap 260206 6 None 865 1147))
    (Wire 3 (Tap 260208 3 None 865 1149))))
    (Cat (Cat (Wire 1 (Tap 297604 1 None 297 944))
    (Wire 2 (Tap 297613 2 None 743 509)))
    (Cat (Wire 7 (Tap 260209 7 None 865 1150))
    (Wire 32 (Tap 260211 32 None 865 1152)))))
    (Cat (Cat (Cat (Wire 7 (Tap 260221 7 None 865 1162))
    (Wire 1 (Tap 260220 1 None 865 1161)))
    (Cat (Wire 6 (Tap 260224 6 None 865 1165))
    (Wire 1 (Tap 260223 1 None 865 1164))))
    (Cat (Cat (Wire 7 (Tap 297614 7 None 782 310))
    (Wire 1 (Tap 260205 1 None 865 1146)))
    (Cat (Wire 6 (Tap 297615 6 None 620 433))
    (Wire 5 (Tap 260212 5 None 865 1153)))))))
    (L 87656 482 108) (L 322050 475 313) (L 297603 783 229) (L 297597 784 99) (L 260202 865 1143);
  Entry (Path (L 320446 781 993)
    (Stage (WbRobLine.Path (L 60734 315 37) (L 60735 322 438)) (L 320433 782 157) (L 378638 7 292) (L 320434 782 440) (L 320435 782 592))
    (Stage (WbRobLine.Path (L 60747 315 170) (L 60748 322 569)) (L 320422 782 741) (L 378635 7 289) (L 320423 783 11) (L 320424 783 159)))
    (Cat (Cat (Cat (Wire 32 (Tap 320424 32 None 783 159))
    (Wire 6 (Tap 256979 6 None 863 897)))
    (Cat (Cat (Wire 6 (Tap 257003 6 None 863 921))
    (Wire 7 (Tap 256982 7 None 863 900)))
    (Cat (Wire 7 (Tap 256996 7 None 863 914))
    (Wire 1 (Tap 256994 1 None 863 912)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 256981 1 None 863 899))
    (Wire 1 (Tap 256980 1 None 863 898)))
    (Cat (Wire 6 (Tap 256987 6 None 863 905))
    (Wire 3 (Tap 256989 3 None 863 907))))
    (Cat (Cat (Wire 1 (Tap 320417 1 None 297 833))
    (Wire 2 (Tap 320426 2 None 743 287)))
    (Cat (Wire 7 (Tap 256990 7 None 863 908))
    (Wire 32 (Tap 256992 32 None 863 910)))))
    (Cat (Cat (Cat (Wire 7 (Tap 257002 7 None 863 920))
    (Wire 1 (Tap 257001 1 None 863 919)))
    (Cat (Wire 6 (Tap 257005 6 None 863 923))
    (Wire 1 (Tap 257004 1 None 863 922))))
    (Cat (Cat (Wire 7 (Tap 320427 7 None 782 199))
    (Wire 1 (Tap 256986 1 None 863 904)))
    (Cat (Wire 6 (Tap 320428 6 None 619 662))
    (Wire 5 (Tap 256993 5 None 863 911)))))))
    (L 60762 481 937) (L 322219 475 292) (L 320416 784 32) (L 320410 784 210) (L 256983 863 901);
  Entry (Path (L 317152 781 977)
    (Stage (WbRobLine.Path (L 64600 315 53) (L 64601 322 454)) (L 317140 782 141) (L 377696 6 1638) (L 317141 782 424) (L 317142 782 576))
    (Stage (WbRobLine.Path (L 64612 315 186) (L 64613 322 585)) (L 317130 782 725) (L 377693 6 1635) (L 317131 782 872) (L 317132 783 143)))
    (Cat (Cat (Cat (Wire 32 (Tap 317132 32 None 783 143))
    (Wire 6 (Tap 257443 6 None 863 1361)))
    (Cat (Cat (Wire 6 (Tap 257467 6 None 863 1385))
    (Wire 7 (Tap 257446 7 None 863 1364)))
    (Cat (Wire 7 (Tap 257460 7 None 863 1378))
    (Wire 1 (Tap 257458 1 None 863 1376)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 257445 1 None 863 1363))
    (Wire 1 (Tap 257444 1 None 863 1362)))
    (Cat (Wire 6 (Tap 257451 6 None 863 1369))
    (Wire 3 (Tap 257453 3 None 863 1371))))
    (Cat (Cat (Wire 1 (Tap 317125 1 None 297 849))
    (Wire 2 (Tap 317133 2 None 743 319)))
    (Cat (Wire 7 (Tap 257454 7 None 863 1372))
    (Wire 32 (Tap 257456 32 None 863 1374)))))
    (Cat (Cat (Cat (Wire 7 (Tap 257466 7 None 863 1384))
    (Wire 1 (Tap 257465 1 None 863 1383)))
    (Cat (Wire 6 (Tap 257469 6 None 863 1387))
    (Wire 1 (Tap 257468 1 None 863 1386))))
    (Cat (Cat (Wire 7 (Tap 317134 7 None 782 215))
    (Wire 1 (Tap 257450 1 None 863 1368)))
    (Cat (Wire 6 (Tap 317135 6 None 619 774))
    (Wire 5 (Tap 257457 5 None 863 1375)))))))
    (L 64627 482 13) (L 322195 475 295) (L 317124 784 16) (L 317117 784 194) (L 257447 863 1365);
  Entry (Path (L 313855 781 961)
    (Stage (WbRobLine.Path (L 68514 315 69) (L 68515 322 470)) (L 313843 782 125) (L 376654 6 596) (L 313844 782 408) (L 313845 782 560))
    (Stage (WbRobLine.Path (L 68527 315 202) (L 68528 322 601)) (L 313832 782 709) (L 376650 6 592) (L 313833 782 856) (L 313834 783 127)))
    (Cat (Cat (Cat (Wire 32 (Tap 313834 32 None 783 127))
    (Wire 6 (Tap 257907 6 None 864 339)))
    (Cat (Cat (Wire 6 (Tap 257931 6 None 864 363))
    (Wire 7 (Tap 257910 7 None 864 342)))
    (Cat (Wire 7 (Tap 257924 7 None 864 356))
    (Wire 1 (Tap 257922 1 None 864 354)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 257909 1 None 864 341))
    (Wire 1 (Tap 257908 1 None 864 340)))
    (Cat (Wire 6 (Tap 257915 6 None 864 347))
    (Wire 3 (Tap 257917 3 None 864 349))))
    (Cat (Cat (Wire 1 (Tap 313826 1 None 297 865))
    (Wire 2 (Tap 313835 2 None 743 351)))
    (Cat (Wire 7 (Tap 257918 7 None 864 350))
    (Wire 32 (Tap 257920 32 None 864 352)))))
    (Cat (Cat (Cat (Wire 7 (Tap 257930 7 None 864 362))
    (Wire 1 (Tap 257929 1 None 864 361)))
    (Cat (Wire 6 (Tap 257933 6 None 864 365))
    (Wire 1 (Tap 257932 1 None 864 364))))
    (Cat (Cat (Wire 7 (Tap 313836 7 None 782 231))
    (Wire 1 (Tap 257914 1 None 864 346)))
    (Cat (Wire 6 (Tap 313837 6 None 619 886))
    (Wire 5 (Tap 257921 5 None 864 353)))))))
    (L 68542 482 29) (L 322171 475 298) (L 313825 784 0) (L 313818 784 178) (L 257911 864 343);
  Entry (Path (L 310602 781 945)
    (Stage (WbRobLine.Path (L 72445 315 85) (L 72446 322 486)) (L 310590 782 109) (L 375711 5 1942) (L 310591 782 392) (L 310592 782 544))
    (Stage (WbRobLine.Path (L 72458 315 218) (L 72459 322 617)) (L 310580 782 693) (L 375708 5 1939) (L 310581 782 840) (L 310582 783 111)))
    (Cat (Cat (Cat (Wire 32 (Tap 310582 32 None 783 111))
    (Wire 6 (Tap 258371 6 None 864 803)))
    (Cat (Cat (Wire 6 (Tap 258395 6 None 864 827))
    (Wire 7 (Tap 258374 7 None 864 806)))
    (Cat (Wire 7 (Tap 258388 7 None 864 820))
    (Wire 1 (Tap 258386 1 None 864 818)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 258373 1 None 864 805))
    (Wire 1 (Tap 258372 1 None 864 804)))
    (Cat (Wire 6 (Tap 258379 6 None 864 811))
    (Wire 3 (Tap 258381 3 None 864 813))))
    (Cat (Cat (Wire 1 (Tap 310575 1 None 297 881))
    (Wire 2 (Tap 310583 2 None 743 383)))
    (Cat (Wire 7 (Tap 258382 7 None 864 814))
    (Wire 32 (Tap 258384 32 None 864 816)))))
    (Cat (Cat (Cat (Wire 7 (Tap 258394 7 None 864 826))
    (Wire 1 (Tap 258393 1 None 864 825)))
    (Cat (Wire 6 (Tap 258397 6 None 864 829))
    (Wire 1 (Tap 258396 1 None 864 828))))
    (Cat (Cat (Wire 7 (Tap 310584 7 None 782 247))
    (Wire 1 (Tap 258378 1 None 864 810)))
    (Cat (Wire 6 (Tap 310585 6 None 619 998))
    (Wire 5 (Tap 258385 5 None 864 817)))))))
    (L 72474 482 45) (L 322147 475 301) (L 310574 783 292) (L 310568 784 162) (L 258375 864 807);
  Entry (Path (L 307262 781 929)
    (Stage (WbRobLine.Path (L 76305 315 101) (L 76306 322 502)) (L 307247 782 93) (L 374699 5 930) (L 307248 782 376) (L 307251 782 528))
    (Stage (WbRobLine.Path (L 76317 315 234) (L 76318 322 633)) (L 307236 782 677) (L 374696 5 927) (L 307237 782 824) (L 307239 783 95)))
    (Cat (Cat (Cat (Wire 32 (Tap 307239 32 None 783 95))
    (Wire 6 (Tap 258835 6 None 864 1267)))
    (Cat (Cat (Wire 6 (Tap 258859 6 None 864 1291))
    (Wire 7 (Tap 258838 7 None 864 1270)))
    (Cat (Wire 7 (Tap 258852 7 None 864 1284))
    (Wire 1 (Tap 258850 1 None 864 1282)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 258837 1 None 864 1269))
    (Wire 1 (Tap 258836 1 None 864 1268)))
    (Cat (Wire 6 (Tap 258843 6 None 864 1275))
    (Wire 3 (Tap 258845 3 None 864 1277))))
    (Cat (Cat (Wire 1 (Tap 307231 1 None 297 897))
    (Wire 2 (Tap 307240 2 None 743 415)))
    (Cat (Wire 7 (Tap 258846 7 None 864 1278))
    (Wire 32 (Tap 258848 32 None 864 1280)))))
    (Cat (Cat (Cat (Wire 7 (Tap 258858 7 None 864 1290))
    (Wire 1 (Tap 258857 1 None 864 1289)))
    (Cat (Wire 6 (Tap 258861 6 None 864 1293))
    (Wire 1 (Tap 258860 1 None 864 1292))))
    (Cat (Cat (Wire 7 (Tap 307241 7 None 782 263))
    (Wire 1 (Tap 258842 1 None 864 1274)))
    (Cat (Wire 6 (Tap 307242 6 None 620 104))
    (Wire 5 (Tap 258849 5 None 864 1281)))))))
    (L 76331 482 61) (L 322123 475 304) (L 307230 783 276) (L 307223 784 146) (L 258839 864 1271);
  Entry (Path (L 304027 781 913)
    (Stage (WbRobLine.Path (L 80071 315 117) (L 80072 322 518)) (L 304014 782 77) (L 373706 4 2225) (L 304015 782 360) (L 304016 782 512))
    (Stage (WbRobLine.Path (L 80084 315 250) (L 80085 322 649)) (L 304003 782 661) (L 373702 4 2221) (L 304004 782 808) (L 304005 783 79)))
    (Cat (Cat (Cat (Wire 32 (Tap 304005 32 None 783 79))
    (Wire 6 (Tap 259299 6 None 865 240)))
    (Cat (Cat (Wire 6 (Tap 259323 6 None 865 264))
    (Wire 7 (Tap 259302 7 None 865 243)))
    (Cat (Wire 7 (Tap 259316 7 None 865 257))
    (Wire 1 (Tap 259314 1 None 865 255)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 259301 1 None 865 242))
    (Wire 1 (Tap 259300 1 None 865 241)))
    (Cat (Wire 6 (Tap 259307 6 None 865 248))
    (Wire 3 (Tap 259309 3 None 865 250))))
    (Cat (Cat (Wire 1 (Tap 303997 1 None 297 913))
    (Wire 2 (Tap 304007 2 None 743 447)))
    (Cat (Wire 7 (Tap 259310 7 None 865 251))
    (Wire 32 (Tap 259312 32 None 865 253)))))
    (Cat (Cat (Cat (Wire 7 (Tap 259322 7 None 865 263))
    (Wire 1 (Tap 259321 1 None 865 262)))
    (Cat (Wire 6 (Tap 259325 6 None 865 266))
    (Wire 1 (Tap 259324 1 None 865 265))))
    (Cat (Cat (Wire 7 (Tap 304008 7 None 782 279))
    (Wire 1 (Tap 259306 1 None 865 247)))
    (Cat (Wire 6 (Tap 304009 6 None 620 216))
    (Wire 5 (Tap 259313 5 None 865 254)))))))
    (L 80099 482 77) (L 322099 475 307) (L 303996 783 260) (L 303990 784 130) (L 259303 865 244);
  Entry (Path (L 300701 781 897)
    (Stage (WbRobLine.Path (L 83971 315 133) (L 83972 322 534)) (L 300689 782 61) (L 372745 4 1264) (L 300690 782 344) (L 300691 782 496))
    (Stage (WbRobLine.Path (L 83984 315 266) (L 83985 322 665)) (L 300679 782 645) (L 372742 4 1261) (L 300680 782 792) (L 300681 783 63)))
    (Cat (Cat (Cat (Wire 32 (Tap 300681 32 None 783 63))
    (Wire 6 (Tap 259763 6 None 865 704)))
    (Cat (Cat (Wire 6 (Tap 259787 6 None 865 728))
    (Wire 7 (Tap 259766 7 None 865 707)))
    (Cat (Wire 7 (Tap 259780 7 None 865 721))
    (Wire 1 (Tap 259778 1 None 865 719)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 259765 1 None 865 706))
    (Wire 1 (Tap 259764 1 None 865 705)))
    (Cat (Wire 6 (Tap 259771 6 None 865 712))
    (Wire 3 (Tap 259773 3 None 865 714))))
    (Cat (Cat (Wire 1 (Tap 300674 1 None 297 929))
    (Wire 2 (Tap 300682 2 None 743 479)))
    (Cat (Wire 7 (Tap 259774 7 None 865 715))
    (Wire 32 (Tap 259776 32 None 865 717)))))
    (Cat (Cat (Cat (Wire 7 (Tap 259786 7 None 865 727))
    (Wire 1 (Tap 259785 1 None 865 726)))
    (Cat (Wire 6 (Tap 259789 6 None 865 730))
    (Wire 1 (Tap 259788 1 None 865 729))))
    (Cat (Cat (Wire 7 (Tap 300683 7 None 782 295))
    (Wire 1 (Tap 259770 1 None 865 711)))
    (Cat (Wire 6 (Tap 300684 6 None 620 328))
    (Wire 5 (Tap 259777 5 None 865 718)))))))
    (L 83999 482 93) (L 322074 475 310) (L 300673 783 244) (L 300667 784 114) (L 259767 865 708);
  Entry (Path (L 297422 781 881)
    (Stage (WbRobLine.Path (L 87870 315 149) (L 87871 322 550)) (L 297408 782 45) (L 371714 4 233) (L 297409 782 328) (L 297410 782 480))
    (Stage (WbRobLine.Path (L 87883 315 282) (L 87884 322 681)) (L 297397 782 629) (L 371710 4 229) (L 297398 782 776) (L 297399 783 47)))
    (Cat (Cat (Cat (Wire 32 (Tap 297399 32 None 783 47))
    (Wire 6 (Tap 260227 6 None 865 1168)))
    (Cat (Cat (Wire 6 (Tap 260251 6 None 865 1192))
    (Wire 7 (Tap 260230 7 None 865 1171)))
    (Cat (Wire 7 (Tap 260244 7 None 865 1185))
    (Wire 1 (Tap 260242 1 None 865 1183)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 260229 1 None 865 1170))
    (Wire 1 (Tap 260228 1 None 865 1169)))
    (Cat (Wire 6 (Tap 260235 6 None 865 1176))
    (Wire 3 (Tap 260237 3 None 865 1178))))
    (Cat (Cat (Wire 1 (Tap 297392 1 None 297 945))
    (Wire 2 (Tap 297401 2 None 743 511)))
    (Cat (Wire 7 (Tap 260238 7 None 865 1179))
    (Wire 32 (Tap 260240 32 None 865 1181)))))
    (Cat (Cat (Cat (Wire 7 (Tap 260250 7 None 865 1191))
    (Wire 1 (Tap 260249 1 None 865 1190)))
    (Cat (Wire 6 (Tap 260253 6 None 865 1194))
    (Wire 1 (Tap 260252 1 None 865 1193))))
    (Cat (Cat (Wire 7 (Tap 297402 7 None 782 311))
    (Wire 1 (Tap 260234 1 None 865 1175)))
    (Cat (Wire 6 (Tap 297403 6 None 620 440))
    (Wire 5 (Tap 260241 5 None 865 1182)))))))
    (L 87899 482 109) (L 322050 475 313) (L 297390 783 228) (L 297384 784 98) (L 260231 865 1172)].
Lemma checked : Forall2 valid (seq 48 16) entries.
Proof. apply (NpcBankCheck.cert [
    false;false;false;false;true;true;true;true;false;false;false;false;false;false;false;false;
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
    false;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;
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
End NpcNextBank3.
