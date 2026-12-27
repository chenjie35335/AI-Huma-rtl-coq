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
Module NpcNextBank4.
Import ArbBus ReadZero NpcNextStage NpcNextCapture.
Definition entries := [
  Entry (Path (L 320241 781 992)
    (Stage (WbRobLine.Path (L 60980 315 38) (L 60981 322 439)) (L 320228 782 156) (L 378579 7 233) (L 320229 782 439) (L 320230 782 591))
    (Stage (WbRobLine.Path (L 60993 315 171) (L 60994 322 570)) (L 320218 782 740) (L 378576 7 230) (L 320219 783 10) (L 320220 783 158)))
    (Cat (Cat (Cat (Wire 32 (Tap 320220 32 None 783 158))
    (Wire 6 (Tap 257008 6 None 863 926)))
    (Cat (Cat (Wire 6 (Tap 257032 6 None 863 950))
    (Wire 7 (Tap 257011 7 None 863 929)))
    (Cat (Wire 7 (Tap 257025 7 None 863 943))
    (Wire 1 (Tap 257023 1 None 863 941)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 257010 1 None 863 928))
    (Wire 1 (Tap 257009 1 None 863 927)))
    (Cat (Wire 6 (Tap 257016 6 None 863 934))
    (Wire 3 (Tap 257018 3 None 863 936))))
    (Cat (Cat (Wire 1 (Tap 320212 1 None 297 834))
    (Wire 2 (Tap 320221 2 None 743 289)))
    (Cat (Wire 7 (Tap 257019 7 None 863 937))
    (Wire 32 (Tap 257021 32 None 863 939)))))
    (Cat (Cat (Cat (Wire 7 (Tap 257031 7 None 863 949))
    (Wire 1 (Tap 257030 1 None 863 948)))
    (Cat (Wire 6 (Tap 257034 6 None 863 952))
    (Wire 1 (Tap 257033 1 None 863 951))))
    (Cat (Cat (Wire 7 (Tap 320222 7 None 782 200))
    (Wire 1 (Tap 257015 1 None 863 933)))
    (Cat (Wire 6 (Tap 320223 6 None 619 669))
    (Wire 5 (Tap 257022 5 None 863 940)))))))
    (L 61009 481 938) (L 322219 475 292) (L 320211 784 31) (L 320205 784 209) (L 257012 863 930);
  Entry (Path (L 316952 781 976)
    (Stage (WbRobLine.Path (L 64837 315 54) (L 64838 322 455)) (L 316938 782 140) (L 377631 6 1573) (L 316939 782 423) (L 316940 782 575))
    (Stage (WbRobLine.Path (L 64850 315 187) (L 64851 322 586)) (L 316926 782 724) (L 377627 6 1569) (L 316928 782 871) (L 316929 783 142)))
    (Cat (Cat (Cat (Wire 32 (Tap 316929 32 None 783 142))
    (Wire 6 (Tap 257472 6 None 863 1390)))
    (Cat (Cat (Wire 6 (Tap 257496 6 None 863 1414))
    (Wire 7 (Tap 257475 7 None 863 1393)))
    (Cat (Wire 7 (Tap 257489 7 None 863 1407))
    (Wire 1 (Tap 257487 1 None 863 1405)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 257474 1 None 863 1392))
    (Wire 1 (Tap 257473 1 None 863 1391)))
    (Cat (Wire 6 (Tap 257480 6 None 863 1398))
    (Wire 3 (Tap 257482 3 None 863 1400))))
    (Cat (Cat (Wire 1 (Tap 316921 1 None 297 850))
    (Wire 2 (Tap 316930 2 None 743 321)))
    (Cat (Wire 7 (Tap 257483 7 None 863 1401))
    (Wire 32 (Tap 257485 32 None 863 1403)))))
    (Cat (Cat (Cat (Wire 7 (Tap 257495 7 None 863 1413))
    (Wire 1 (Tap 257494 1 None 863 1412)))
    (Cat (Wire 6 (Tap 257498 6 None 863 1416))
    (Wire 1 (Tap 257497 1 None 863 1415))))
    (Cat (Cat (Wire 7 (Tap 316931 7 None 782 216))
    (Wire 1 (Tap 257479 1 None 863 1397)))
    (Cat (Wire 6 (Tap 316932 6 None 619 781))
    (Wire 5 (Tap 257486 5 None 863 1404)))))))
    (L 64865 482 14) (L 322195 475 295) (L 316920 784 15) (L 316913 784 193) (L 257476 863 1394);
  Entry (Path (L 313648 781 960)
    (Stage (WbRobLine.Path (L 68758 315 70) (L 68759 322 471)) (L 313635 782 124) (L 376594 6 536) (L 313636 782 407) (L 313637 782 559))
    (Stage (WbRobLine.Path (L 68771 315 203) (L 68772 322 602)) (L 313624 782 708) (L 376591 6 533) (L 313625 782 855) (L 313626 783 126)))
    (Cat (Cat (Cat (Wire 32 (Tap 313626 32 None 783 126))
    (Wire 6 (Tap 257936 6 None 864 368)))
    (Cat (Cat (Wire 6 (Tap 257960 6 None 864 392))
    (Wire 7 (Tap 257939 7 None 864 371)))
    (Cat (Wire 7 (Tap 257953 7 None 864 385))
    (Wire 1 (Tap 257951 1 None 864 383)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 257938 1 None 864 370))
    (Wire 1 (Tap 257937 1 None 864 369)))
    (Cat (Wire 6 (Tap 257944 6 None 864 376))
    (Wire 3 (Tap 257946 3 None 864 378))))
    (Cat (Cat (Wire 1 (Tap 313618 1 None 297 866))
    (Wire 2 (Tap 313627 2 None 743 353)))
    (Cat (Wire 7 (Tap 257947 7 None 864 379))
    (Wire 32 (Tap 257949 32 None 864 381)))))
    (Cat (Cat (Cat (Wire 7 (Tap 257959 7 None 864 391))
    (Wire 1 (Tap 257958 1 None 864 390)))
    (Cat (Wire 6 (Tap 257962 6 None 864 394))
    (Wire 1 (Tap 257961 1 None 864 393))))
    (Cat (Cat (Wire 7 (Tap 313628 7 None 782 232))
    (Wire 1 (Tap 257943 1 None 864 375)))
    (Cat (Wire 6 (Tap 313629 6 None 619 893))
    (Wire 5 (Tap 257950 5 None 864 382)))))))
    (L 68786 482 30) (L 322171 475 298) (L 313617 783 307) (L 313611 784 177) (L 257940 864 372);
  Entry (Path (L 310404 781 944)
    (Stage (WbRobLine.Path (L 72688 315 86) (L 72689 322 487)) (L 310391 782 108) (L 375648 5 1879) (L 310392 782 391) (L 310393 782 543))
    (Stage (WbRobLine.Path (L 72700 315 219) (L 72701 322 618)) (L 310379 782 692) (L 375643 5 1874) (L 310380 782 839) (L 310381 783 110)))
    (Cat (Cat (Cat (Wire 32 (Tap 310381 32 None 783 110))
    (Wire 6 (Tap 258400 6 None 864 832)))
    (Cat (Cat (Wire 6 (Tap 258424 6 None 864 856))
    (Wire 7 (Tap 258403 7 None 864 835)))
    (Cat (Wire 7 (Tap 258417 7 None 864 849))
    (Wire 1 (Tap 258415 1 None 864 847)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 258402 1 None 864 834))
    (Wire 1 (Tap 258401 1 None 864 833)))
    (Cat (Wire 6 (Tap 258408 6 None 864 840))
    (Wire 3 (Tap 258410 3 None 864 842))))
    (Cat (Cat (Wire 1 (Tap 310373 1 None 297 882))
    (Wire 2 (Tap 310383 2 None 743 385)))
    (Cat (Wire 7 (Tap 258411 7 None 864 843))
    (Wire 32 (Tap 258413 32 None 864 845)))))
    (Cat (Cat (Cat (Wire 7 (Tap 258423 7 None 864 855))
    (Wire 1 (Tap 258422 1 None 864 854)))
    (Cat (Wire 6 (Tap 258426 6 None 864 858))
    (Wire 1 (Tap 258425 1 None 864 857))))
    (Cat (Cat (Wire 7 (Tap 310384 7 None 782 248))
    (Wire 1 (Tap 258407 1 None 864 839)))
    (Cat (Wire 6 (Tap 310385 6 None 619 1005))
    (Wire 5 (Tap 258414 5 None 864 846)))))))
    (L 72714 482 46) (L 322147 475 301) (L 310372 783 291) (L 310366 784 161) (L 258404 864 836);
  Entry (Path (L 307049 781 928)
    (Stage (WbRobLine.Path (L 76545 315 102) (L 76546 322 503)) (L 307033 782 92) (L 374639 5 870) (L 307034 782 375) (L 307036 782 527))
    (Stage (WbRobLine.Path (L 76557 315 235) (L 76558 322 634)) (L 307023 782 676) (L 374636 5 867) (L 307024 782 823) (L 307025 783 94)))
    (Cat (Cat (Cat (Wire 32 (Tap 307025 32 None 783 94))
    (Wire 6 (Tap 258864 6 None 864 1296)))
    (Cat (Cat (Wire 6 (Tap 258888 6 None 864 1320))
    (Wire 7 (Tap 258867 7 None 864 1299)))
    (Cat (Wire 7 (Tap 258881 7 None 864 1313))
    (Wire 1 (Tap 258879 1 None 864 1311)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 258866 1 None 864 1298))
    (Wire 1 (Tap 258865 1 None 864 1297)))
    (Cat (Wire 6 (Tap 258872 6 None 864 1304))
    (Wire 3 (Tap 258874 3 None 864 1306))))
    (Cat (Cat (Wire 1 (Tap 307017 1 None 297 898))
    (Wire 2 (Tap 307026 2 None 743 417)))
    (Cat (Wire 7 (Tap 258875 7 None 864 1307))
    (Wire 32 (Tap 258877 32 None 864 1309)))))
    (Cat (Cat (Cat (Wire 7 (Tap 258887 7 None 864 1319))
    (Wire 1 (Tap 258886 1 None 864 1318)))
    (Cat (Wire 6 (Tap 258890 6 None 864 1322))
    (Wire 1 (Tap 258889 1 None 864 1321))))
    (Cat (Cat (Wire 7 (Tap 307027 7 None 782 264))
    (Wire 1 (Tap 258871 1 None 864 1303)))
    (Cat (Wire 6 (Tap 307028 6 None 620 111))
    (Wire 5 (Tap 258878 5 None 864 1310)))))))
    (L 76571 482 62) (L 322123 475 304) (L 307016 783 275) (L 307010 784 145) (L 258868 864 1300);
  Entry (Path (L 303816 781 912)
    (Stage (WbRobLine.Path (L 80313 315 118) (L 80314 322 519)) (L 303803 782 76) (L 373639 4 2158) (L 303804 782 359) (L 303805 782 511))
    (Stage (WbRobLine.Path (L 80326 315 251) (L 80327 322 650)) (L 303792 782 660) (L 373635 4 2154) (L 303793 782 807) (L 303794 783 78)))
    (Cat (Cat (Cat (Wire 32 (Tap 303794 32 None 783 78))
    (Wire 6 (Tap 259328 6 None 865 269)))
    (Cat (Cat (Wire 6 (Tap 259352 6 None 865 293))
    (Wire 7 (Tap 259331 7 None 865 272)))
    (Cat (Wire 7 (Tap 259345 7 None 865 286))
    (Wire 1 (Tap 259343 1 None 865 284)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 259330 1 None 865 271))
    (Wire 1 (Tap 259329 1 None 865 270)))
    (Cat (Wire 6 (Tap 259336 6 None 865 277))
    (Wire 3 (Tap 259338 3 None 865 279))))
    (Cat (Cat (Wire 1 (Tap 303786 1 None 297 914))
    (Wire 2 (Tap 303795 2 None 743 449)))
    (Cat (Wire 7 (Tap 259339 7 None 865 280))
    (Wire 32 (Tap 259341 32 None 865 282)))))
    (Cat (Cat (Cat (Wire 7 (Tap 259351 7 None 865 292))
    (Wire 1 (Tap 259350 1 None 865 291)))
    (Cat (Wire 6 (Tap 259354 6 None 865 295))
    (Wire 1 (Tap 259353 1 None 865 294))))
    (Cat (Cat (Wire 7 (Tap 303796 7 None 782 280))
    (Wire 1 (Tap 259335 1 None 865 276)))
    (Cat (Wire 6 (Tap 303798 6 None 620 223))
    (Wire 5 (Tap 259342 5 None 865 283)))))))
    (L 80341 482 78) (L 322099 475 307) (L 303785 783 259) (L 303778 784 129) (L 259332 865 273);
  Entry (Path (L 300511 781 896)
    (Stage (WbRobLine.Path (L 84214 315 134) (L 84215 322 535)) (L 300499 782 60) (L 372690 4 1209) (L 300500 782 343) (L 300501 782 495))
    (Stage (WbRobLine.Path (L 84227 315 267) (L 84228 322 666)) (L 300489 782 644) (L 372687 4 1206) (L 300490 782 791) (L 300491 783 62)))
    (Cat (Cat (Cat (Wire 32 (Tap 300491 32 None 783 62))
    (Wire 6 (Tap 259792 6 None 865 733)))
    (Cat (Cat (Wire 6 (Tap 259816 6 None 865 757))
    (Wire 7 (Tap 259795 7 None 865 736)))
    (Cat (Wire 7 (Tap 259809 7 None 865 750))
    (Wire 1 (Tap 259807 1 None 865 748)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 259794 1 None 865 735))
    (Wire 1 (Tap 259793 1 None 865 734)))
    (Cat (Wire 6 (Tap 259800 6 None 865 741))
    (Wire 3 (Tap 259802 3 None 865 743))))
    (Cat (Cat (Wire 1 (Tap 300483 1 None 297 930))
    (Wire 2 (Tap 300492 2 None 743 481)))
    (Cat (Wire 7 (Tap 259803 7 None 865 744))
    (Wire 32 (Tap 259805 32 None 865 746)))))
    (Cat (Cat (Cat (Wire 7 (Tap 259815 7 None 865 756))
    (Wire 1 (Tap 259814 1 None 865 755)))
    (Cat (Wire 6 (Tap 259818 6 None 865 759))
    (Wire 1 (Tap 259817 1 None 865 758))))
    (Cat (Cat (Wire 7 (Tap 300493 7 None 782 296))
    (Wire 1 (Tap 259799 1 None 865 740)))
    (Cat (Wire 6 (Tap 300494 6 None 620 335))
    (Wire 5 (Tap 259806 5 None 865 747)))))))
    (L 84242 482 94) (L 322074 475 310) (L 300482 783 243) (L 300475 784 113) (L 259796 865 737);
  Entry (Path (L 297213 781 880)
    (Stage (WbRobLine.Path (L 88114 315 150) (L 88115 322 551)) (L 297199 782 44) (L 371652 4 171) (L 297200 782 327) (L 297202 782 479))
    (Stage (WbRobLine.Path (L 88127 315 283) (L 88128 322 682)) (L 297188 782 628) (L 371649 4 168) (L 297189 782 775) (L 297191 783 46)))
    (Cat (Cat (Cat (Wire 32 (Tap 297191 32 None 783 46))
    (Wire 6 (Tap 260256 6 None 865 1197)))
    (Cat (Cat (Wire 6 (Tap 260280 6 None 865 1221))
    (Wire 7 (Tap 260259 7 None 865 1200)))
    (Cat (Wire 7 (Tap 260273 7 None 865 1214))
    (Wire 1 (Tap 260271 1 None 865 1212)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 260258 1 None 865 1199))
    (Wire 1 (Tap 260257 1 None 865 1198)))
    (Cat (Wire 6 (Tap 260264 6 None 865 1205))
    (Wire 3 (Tap 260266 3 None 865 1207))))
    (Cat (Cat (Wire 1 (Tap 297183 1 None 297 946))
    (Wire 2 (Tap 297192 2 None 743 513)))
    (Cat (Wire 7 (Tap 260267 7 None 865 1208))
    (Wire 32 (Tap 260269 32 None 865 1210)))))
    (Cat (Cat (Cat (Wire 7 (Tap 260279 7 None 865 1220))
    (Wire 1 (Tap 260278 1 None 865 1219)))
    (Cat (Wire 6 (Tap 260282 6 None 865 1223))
    (Wire 1 (Tap 260281 1 None 865 1222))))
    (Cat (Cat (Wire 7 (Tap 297193 7 None 782 312))
    (Wire 1 (Tap 260263 1 None 865 1204)))
    (Cat (Wire 6 (Tap 297194 6 None 620 447))
    (Wire 5 (Tap 260270 5 None 865 1211)))))))
    (L 88143 482 110) (L 322050 475 313) (L 297182 783 227) (L 297175 784 97) (L 260260 865 1201);
  Entry (Path (L 320034 781 991)
    (Stage (WbRobLine.Path (L 61225 315 39) (L 61226 322 440)) (L 320021 782 155) (L 378521 7 175) (L 320022 782 438) (L 320023 782 590))
    (Stage (WbRobLine.Path (L 61238 315 172) (L 61239 322 571)) (L 320010 782 739) (L 378518 7 172) (L 320011 783 9) (L 320012 783 157)))
    (Cat (Cat (Cat (Wire 32 (Tap 320012 32 None 783 157))
    (Wire 6 (Tap 257037 6 None 863 955)))
    (Cat (Cat (Wire 6 (Tap 257061 6 None 863 979))
    (Wire 7 (Tap 257040 7 None 863 958)))
    (Cat (Wire 7 (Tap 257054 7 None 863 972))
    (Wire 1 (Tap 257052 1 None 863 970)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 257039 1 None 863 957))
    (Wire 1 (Tap 257038 1 None 863 956)))
    (Cat (Wire 6 (Tap 257045 6 None 863 963))
    (Wire 3 (Tap 257047 3 None 863 965))))
    (Cat (Cat (Wire 1 (Tap 320004 1 None 297 835))
    (Wire 2 (Tap 320013 2 None 743 291)))
    (Cat (Wire 7 (Tap 257048 7 None 863 966))
    (Wire 32 (Tap 257050 32 None 863 968)))))
    (Cat (Cat (Cat (Wire 7 (Tap 257060 7 None 863 978))
    (Wire 1 (Tap 257059 1 None 863 977)))
    (Cat (Wire 6 (Tap 257063 6 None 863 981))
    (Wire 1 (Tap 257062 1 None 863 980))))
    (Cat (Cat (Wire 7 (Tap 320014 7 None 782 201))
    (Wire 1 (Tap 257044 1 None 863 962)))
    (Cat (Wire 6 (Tap 320015 6 None 619 676))
    (Wire 5 (Tap 257051 5 None 863 969)))))))
    (L 61253 481 939) (L 322219 475 292) (L 320003 784 30) (L 319997 784 208) (L 257041 863 959);
  Entry (Path (L 316744 781 975)
    (Stage (WbRobLine.Path (L 65077 315 55) (L 65078 322 456)) (L 316730 782 139) (L 377562 6 1504) (L 316732 782 422) (L 316733 782 574))
    (Stage (WbRobLine.Path (L 65090 315 188) (L 65091 322 587)) (L 316719 782 723) (L 377557 6 1499) (L 316720 782 870) (L 316721 783 141)))
    (Cat (Cat (Cat (Wire 32 (Tap 316721 32 None 783 141))
    (Wire 6 (Tap 257501 6 None 863 1419)))
    (Cat (Cat (Wire 6 (Tap 257525 6 None 863 1443))
    (Wire 7 (Tap 257504 7 None 863 1422)))
    (Cat (Wire 7 (Tap 257518 7 None 863 1436))
    (Wire 1 (Tap 257516 1 None 863 1434)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 257503 1 None 863 1421))
    (Wire 1 (Tap 257502 1 None 863 1420)))
    (Cat (Wire 6 (Tap 257509 6 None 863 1427))
    (Wire 3 (Tap 257511 3 None 863 1429))))
    (Cat (Cat (Wire 1 (Tap 316714 1 None 297 851))
    (Wire 2 (Tap 316722 2 None 743 323)))
    (Cat (Wire 7 (Tap 257512 7 None 863 1430))
    (Wire 32 (Tap 257514 32 None 863 1432)))))
    (Cat (Cat (Cat (Wire 7 (Tap 257524 7 None 863 1442))
    (Wire 1 (Tap 257523 1 None 863 1441)))
    (Cat (Wire 6 (Tap 257527 6 None 863 1445))
    (Wire 1 (Tap 257526 1 None 863 1444))))
    (Cat (Cat (Wire 7 (Tap 316723 7 None 782 217))
    (Wire 1 (Tap 257508 1 None 863 1426)))
    (Cat (Wire 6 (Tap 316724 6 None 619 788))
    (Wire 5 (Tap 257515 5 None 863 1433)))))))
    (L 65104 482 15) (L 322195 475 295) (L 316713 784 14) (L 316707 784 192) (L 257505 863 1423);
  Entry (Path (L 313441 781 959)
    (Stage (WbRobLine.Path (L 69004 315 71) (L 69005 322 472)) (L 313428 782 123) (L 376540 6 482) (L 313429 782 406) (L 313430 782 558))
    (Stage (WbRobLine.Path (L 69017 315 204) (L 69018 322 603)) (L 313417 782 707) (L 376537 6 479) (L 313418 782 854) (L 313419 783 125)))
    (Cat (Cat (Cat (Wire 32 (Tap 313419 32 None 783 125))
    (Wire 6 (Tap 257965 6 None 864 397)))
    (Cat (Cat (Wire 6 (Tap 257989 6 None 864 421))
    (Wire 7 (Tap 257968 7 None 864 400)))
    (Cat (Wire 7 (Tap 257982 7 None 864 414))
    (Wire 1 (Tap 257980 1 None 864 412)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 257967 1 None 864 399))
    (Wire 1 (Tap 257966 1 None 864 398)))
    (Cat (Wire 6 (Tap 257973 6 None 864 405))
    (Wire 3 (Tap 257975 3 None 864 407))))
    (Cat (Cat (Wire 1 (Tap 313412 1 None 297 867))
    (Wire 2 (Tap 313420 2 None 743 355)))
    (Cat (Wire 7 (Tap 257976 7 None 864 408))
    (Wire 32 (Tap 257978 32 None 864 410)))))
    (Cat (Cat (Cat (Wire 7 (Tap 257988 7 None 864 420))
    (Wire 1 (Tap 257987 1 None 864 419)))
    (Cat (Wire 6 (Tap 257991 6 None 864 423))
    (Wire 1 (Tap 257990 1 None 864 422))))
    (Cat (Cat (Wire 7 (Tap 313421 7 None 782 233))
    (Wire 1 (Tap 257972 1 None 864 404)))
    (Cat (Wire 6 (Tap 313423 6 None 619 900))
    (Wire 5 (Tap 257979 5 None 864 411)))))))
    (L 69033 482 31) (L 322171 475 298) (L 313411 783 306) (L 313404 784 176) (L 257969 864 401);
  Entry (Path (L 310194 781 943)
    (Stage (WbRobLine.Path (L 72924 315 87) (L 72925 322 488)) (L 310181 782 107) (L 375578 5 1809) (L 310182 782 390) (L 310183 782 542))
    (Stage (WbRobLine.Path (L 72936 315 220) (L 72937 322 619)) (L 310168 782 691) (L 375572 5 1803) (L 310169 782 838) (L 310170 783 109)))
    (Cat (Cat (Cat (Wire 32 (Tap 310170 32 None 783 109))
    (Wire 6 (Tap 258429 6 None 864 861)))
    (Cat (Cat (Wire 6 (Tap 258453 6 None 864 885))
    (Wire 7 (Tap 258432 7 None 864 864)))
    (Cat (Wire 7 (Tap 258446 7 None 864 878))
    (Wire 1 (Tap 258444 1 None 864 876)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 258431 1 None 864 863))
    (Wire 1 (Tap 258430 1 None 864 862)))
    (Cat (Wire 6 (Tap 258437 6 None 864 869))
    (Wire 3 (Tap 258439 3 None 864 871))))
    (Cat (Cat (Wire 1 (Tap 310162 1 None 297 883))
    (Wire 2 (Tap 310173 2 None 743 387)))
    (Cat (Wire 7 (Tap 258440 7 None 864 872))
    (Wire 32 (Tap 258442 32 None 864 874)))))
    (Cat (Cat (Cat (Wire 7 (Tap 258452 7 None 864 884))
    (Wire 1 (Tap 258451 1 None 864 883)))
    (Cat (Wire 6 (Tap 258455 6 None 864 887))
    (Wire 1 (Tap 258454 1 None 864 886))))
    (Cat (Cat (Wire 7 (Tap 310174 7 None 782 249))
    (Wire 1 (Tap 258436 1 None 864 868)))
    (Cat (Wire 6 (Tap 310175 6 None 620 6))
    (Wire 5 (Tap 258443 5 None 864 875)))))))
    (L 72952 482 47) (L 322147 475 301) (L 310161 783 290) (L 310154 784 160) (L 258433 864 865);
  Entry (Path (L 306850 781 927)
    (Stage (WbRobLine.Path (L 76776 315 103) (L 76777 322 504)) (L 306838 782 91) (L 374584 5 815) (L 306839 782 374) (L 306840 782 526))
    (Stage (WbRobLine.Path (L 76788 315 236) (L 76789 322 635)) (L 306828 782 675) (L 374581 5 812) (L 306829 782 822) (L 306830 783 93)))
    (Cat (Cat (Cat (Wire 32 (Tap 306830 32 None 783 93))
    (Wire 6 (Tap 258893 6 None 864 1325)))
    (Cat (Cat (Wire 6 (Tap 258917 6 None 864 1349))
    (Wire 7 (Tap 258896 7 None 864 1328)))
    (Cat (Wire 7 (Tap 258910 7 None 864 1342))
    (Wire 1 (Tap 258908 1 None 864 1340)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 258895 1 None 864 1327))
    (Wire 1 (Tap 258894 1 None 864 1326)))
    (Cat (Wire 6 (Tap 258901 6 None 864 1333))
    (Wire 3 (Tap 258903 3 None 864 1335))))
    (Cat (Cat (Wire 1 (Tap 306823 1 None 297 899))
    (Wire 2 (Tap 306831 2 None 743 419)))
    (Cat (Wire 7 (Tap 258904 7 None 864 1336))
    (Wire 32 (Tap 258906 32 None 864 1338)))))
    (Cat (Cat (Cat (Wire 7 (Tap 258916 7 None 864 1348))
    (Wire 1 (Tap 258915 1 None 864 1347)))
    (Cat (Wire 6 (Tap 258919 6 None 864 1351))
    (Wire 1 (Tap 258918 1 None 864 1350))))
    (Cat (Cat (Wire 7 (Tap 306832 7 None 782 265))
    (Wire 1 (Tap 258900 1 None 864 1332)))
    (Cat (Wire 6 (Tap 306833 6 None 620 118))
    (Wire 5 (Tap 258907 5 None 864 1339)))))))
    (L 76802 482 63) (L 322123 475 304) (L 306822 783 274) (L 306816 784 144) (L 258897 864 1329);
  Entry (Path (L 303612 781 911)
    (Stage (WbRobLine.Path (L 80556 315 119) (L 80557 322 520)) (L 303599 782 75) (L 373573 4 2092) (L 303600 782 358) (L 303601 782 510))
    (Stage (WbRobLine.Path (L 80568 315 252) (L 80569 322 651)) (L 303589 782 659) (L 373570 4 2089) (L 303590 782 806) (L 303591 783 77)))
    (Cat (Cat (Cat (Wire 32 (Tap 303591 32 None 783 77))
    (Wire 6 (Tap 259357 6 None 865 298)))
    (Cat (Cat (Wire 6 (Tap 259381 6 None 865 322))
    (Wire 7 (Tap 259360 7 None 865 301)))
    (Cat (Wire 7 (Tap 259374 7 None 865 315))
    (Wire 1 (Tap 259372 1 None 865 313)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 259359 1 None 865 300))
    (Wire 1 (Tap 259358 1 None 865 299)))
    (Cat (Wire 6 (Tap 259365 6 None 865 306))
    (Wire 3 (Tap 259367 3 None 865 308))))
    (Cat (Cat (Wire 1 (Tap 303582 1 None 297 915))
    (Wire 2 (Tap 303592 2 None 743 451)))
    (Cat (Wire 7 (Tap 259368 7 None 865 309))
    (Wire 32 (Tap 259370 32 None 865 311)))))
    (Cat (Cat (Cat (Wire 7 (Tap 259380 7 None 865 321))
    (Wire 1 (Tap 259379 1 None 865 320)))
    (Cat (Wire 6 (Tap 259383 6 None 865 324))
    (Wire 1 (Tap 259382 1 None 865 323))))
    (Cat (Cat (Wire 7 (Tap 303593 7 None 782 281))
    (Wire 1 (Tap 259364 1 None 865 305)))
    (Cat (Wire 6 (Tap 303594 6 None 620 230))
    (Wire 5 (Tap 259371 5 None 865 312)))))))
    (L 80583 482 79) (L 322099 475 307) (L 303581 783 258) (L 303574 784 128) (L 259361 865 302);
  Entry (Path (L 300310 781 895)
    (Stage (WbRobLine.Path (L 84459 315 135) (L 84460 322 536)) (L 300295 782 59) (L 372624 4 1143) (L 300297 782 342) (L 300298 782 494))
    (Stage (WbRobLine.Path (L 84472 315 268) (L 84473 322 667)) (L 300284 782 643) (L 372619 4 1138) (L 300285 782 790) (L 300286 783 61)))
    (Cat (Cat (Cat (Wire 32 (Tap 300286 32 None 783 61))
    (Wire 6 (Tap 259821 6 None 865 762)))
    (Cat (Cat (Wire 6 (Tap 259845 6 None 865 786))
    (Wire 7 (Tap 259824 7 None 865 765)))
    (Cat (Wire 7 (Tap 259838 7 None 865 779))
    (Wire 1 (Tap 259836 1 None 865 777)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 259823 1 None 865 764))
    (Wire 1 (Tap 259822 1 None 865 763)))
    (Cat (Wire 6 (Tap 259829 6 None 865 770))
    (Wire 3 (Tap 259831 3 None 865 772))))
    (Cat (Cat (Wire 1 (Tap 300278 1 None 297 931))
    (Wire 2 (Tap 300287 2 None 743 483)))
    (Cat (Wire 7 (Tap 259832 7 None 865 773))
    (Wire 32 (Tap 259834 32 None 865 775)))))
    (Cat (Cat (Cat (Wire 7 (Tap 259844 7 None 865 785))
    (Wire 1 (Tap 259843 1 None 865 784)))
    (Cat (Wire 6 (Tap 259847 6 None 865 788))
    (Wire 1 (Tap 259846 1 None 865 787))))
    (Cat (Cat (Wire 7 (Tap 300289 7 None 782 297))
    (Wire 1 (Tap 259828 1 None 865 769)))
    (Cat (Wire 6 (Tap 300290 6 None 620 342))
    (Wire 5 (Tap 259835 5 None 865 776)))))))
    (L 84487 482 95) (L 322074 475 310) (L 300277 783 242) (L 300270 784 112) (L 259825 865 766);
  Entry (Path (L 297005 781 879)
    (Stage (WbRobLine.Path (L 88358 315 151) (L 88359 322 552)) (L 296991 782 43) (L 371596 4 115) (L 296992 782 326) (L 296994 782 478))
    (Stage (WbRobLine.Path (L 88371 315 284) (L 88372 322 683)) (L 296980 782 627) (L 371593 4 112) (L 296981 782 774) (L 296983 783 45)))
    (Cat (Cat (Cat (Wire 32 (Tap 296983 32 None 783 45))
    (Wire 6 (Tap 260285 6 None 865 1226)))
    (Cat (Cat (Wire 6 (Tap 260309 6 None 865 1250))
    (Wire 7 (Tap 260288 7 None 865 1229)))
    (Cat (Wire 7 (Tap 260302 7 None 865 1243))
    (Wire 1 (Tap 260300 1 None 865 1241)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 260287 1 None 865 1228))
    (Wire 1 (Tap 260286 1 None 865 1227)))
    (Cat (Wire 6 (Tap 260293 6 None 865 1234))
    (Wire 3 (Tap 260295 3 None 865 1236))))
    (Cat (Cat (Wire 1 (Tap 296975 1 None 297 947))
    (Wire 2 (Tap 296984 2 None 743 515)))
    (Cat (Wire 7 (Tap 260296 7 None 865 1237))
    (Wire 32 (Tap 260298 32 None 865 1239)))))
    (Cat (Cat (Cat (Wire 7 (Tap 260308 7 None 865 1249))
    (Wire 1 (Tap 260307 1 None 865 1248)))
    (Cat (Wire 6 (Tap 260311 6 None 865 1252))
    (Wire 1 (Tap 260310 1 None 865 1251))))
    (Cat (Cat (Wire 7 (Tap 296985 7 None 782 313))
    (Wire 1 (Tap 260292 1 None 865 1233)))
    (Cat (Wire 6 (Tap 296986 6 None 620 454))
    (Wire 5 (Tap 260299 5 None 865 1240)))))))
    (L 88387 482 111) (L 322050 475 313) (L 296974 783 226) (L 296966 784 96) (L 260289 865 1230)].
Lemma checked : Forall2 valid (seq 64 16) entries.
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
End NpcNextBank4.
