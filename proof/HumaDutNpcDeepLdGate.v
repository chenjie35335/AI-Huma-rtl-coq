From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.

From Huma Require Import HumaDutBus.
Import Bus.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutReadZero.

From Huma Require Import HumaDutLdOwnerRead.

From Huma Require Import HumaDutNpcBankCheck HumaDutResultCheck HumaDutNpcDeepLdRotate HumaDutNpcDeepLdState HumaDutLdOwnerPins HumaDutStq.
Module NpcDeepLdGate.
Import ReadZero NpcBankCheck.
Record row:=Row { ready:link; rdy_eq:link; ok:link; current:link; wake:link;
 parked:link; dead:link; bad:link; kill:link; flush:link; post:link; data:link;
 alive:link; pre:link; alloc:link; earlier:link }.
Definition pages:=[13;106;288;295;296;575;584;585;586;745;751;754;777;778;779;837;838;839;840;855;856]%nat.
Local Definition pin_at (k p i:Z) := ReadZero.L k (Z.to_nat p) (Z.to_nat i).
Definition rows:=[Row (pin_at 129965 296 409) (pin_at 129962 13 454) (pin_at 129964 295 86) (pin_at 245642 855 791) (pin_at 129938 586 100) (pin_at 129937 584 835) (pin_at 129867 288 140) (pin_at 129866 106 15) (pin_at 129860 778 548) (pin_at 129859 777 286) (pin_at 358477 838 284) (pin_at 358473 838 114) (pin_at 129861 779 64) (pin_at 129852 754 908) (pin_at 129655 745 192) (pin_at 129851 751 125);
Row (pin_at 130377 296 411) (pin_at 130375 13 527) (pin_at 130376 295 88) (pin_at 245917 855 1066) (pin_at 130350 586 97) (pin_at 130348 584 832) (pin_at 130280 288 141) (pin_at 130279 106 16) (pin_at 130274 778 549) (pin_at 130273 777 287) (pin_at 358039 838 282) (pin_at 358035 838 112) (pin_at 130275 779 66) (pin_at 130267 754 907) (pin_at 130077 745 193) (pin_at 130266 751 124);
Row (pin_at 130791 296 413) (pin_at 130789 13 536) (pin_at 130790 295 90) (pin_at 246192 855 1341) (pin_at 130766 586 94) (pin_at 130765 584 829) (pin_at 130695 288 142) (pin_at 130694 106 17) (pin_at 130689 778 550) (pin_at 130688 777 288) (pin_at 357631 838 280) (pin_at 357626 838 110) (pin_at 130690 779 68) (pin_at 130682 754 906) (pin_at 130487 745 194) (pin_at 130680 751 123);
Row (pin_at 131205 296 415) (pin_at 131202 13 545) (pin_at 131203 295 92) (pin_at 246467 855 1616) (pin_at 131179 586 91) (pin_at 131178 584 826) (pin_at 131110 288 143) (pin_at 131108 106 18) (pin_at 131103 778 551) (pin_at 131102 777 289) (pin_at 357194 838 278) (pin_at 357190 838 108) (pin_at 131104 779 70) (pin_at 131095 754 905) (pin_at 130902 745 195) (pin_at 131094 751 122);
Row (pin_at 131596 296 417) (pin_at 131594 13 554) (pin_at 131595 295 94) (pin_at 246742 856 232) (pin_at 131570 586 88) (pin_at 131569 584 823) (pin_at 131507 288 144) (pin_at 131506 106 19) (pin_at 131501 778 552) (pin_at 131500 777 290) (pin_at 356785 838 276) (pin_at 356780 838 106) (pin_at 131502 779 72) (pin_at 131494 754 904) (pin_at 131307 745 196) (pin_at 131493 751 121);
Row (pin_at 132015 296 419) (pin_at 132013 13 563) (pin_at 132014 295 96) (pin_at 247017 856 507) (pin_at 131988 586 85) (pin_at 131987 584 820) (pin_at 131911 288 145) (pin_at 131910 106 20) (pin_at 131904 778 553) (pin_at 131903 777 291) (pin_at 356336 838 274) (pin_at 356331 838 104) (pin_at 131905 779 74) (pin_at 131897 754 903) (pin_at 131692 745 197) (pin_at 131895 751 120);
Row (pin_at 132414 296 421) (pin_at 132412 13 572) (pin_at 132413 295 98) (pin_at 247142 856 632) (pin_at 132388 586 82) (pin_at 132387 584 817) (pin_at 132326 288 146) (pin_at 132325 106 21) (pin_at 132320 778 554) (pin_at 132319 777 292) (pin_at 355880 838 272) (pin_at 355875 838 102) (pin_at 132321 779 76) (pin_at 132313 754 902) (pin_at 132127 745 198) (pin_at 132312 751 119);
Row (pin_at 132780 296 423) (pin_at 132778 13 582) (pin_at 132779 295 100) (pin_at 247167 856 657) (pin_at 132757 586 79) (pin_at 132756 584 814) (pin_at 132702 288 147) (pin_at 132701 106 22) (pin_at 132696 778 555) (pin_at 132695 777 293) (pin_at 355436 838 270) (pin_at 355431 838 100) (pin_at 132697 779 78) (pin_at 132689 754 901) (pin_at 132517 745 199) (pin_at 132688 751 118);
Row (pin_at 133171 296 425) (pin_at 133169 13 591) (pin_at 133170 295 102) (pin_at 247192 856 682) (pin_at 133146 586 76) (pin_at 133145 584 811) (pin_at 133081 288 148) (pin_at 133080 106 23) (pin_at 133075 778 556) (pin_at 133074 777 294) (pin_at 354982 838 268) (pin_at 354977 838 98) (pin_at 133076 779 80) (pin_at 133068 754 900) (pin_at 132879 745 200) (pin_at 133066 751 117);
Row (pin_at 133570 296 427) (pin_at 133568 13 600) (pin_at 133569 295 104) (pin_at 247217 856 707) (pin_at 133546 586 73) (pin_at 133545 584 808) (pin_at 133479 288 149) (pin_at 133478 106 24) (pin_at 133473 778 557) (pin_at 133472 777 295) (pin_at 354526 838 266) (pin_at 354522 838 96) (pin_at 133474 779 82) (pin_at 133466 754 899) (pin_at 133275 745 201) (pin_at 133465 751 116);
Row (pin_at 133963 296 429) (pin_at 133960 13 609) (pin_at 133962 295 106) (pin_at 245667 855 816) (pin_at 133935 586 67) (pin_at 133934 584 802) (pin_at 133865 288 150) (pin_at 133864 106 25) (pin_at 133858 778 558) (pin_at 133857 777 296) (pin_at 354094 838 262) (pin_at 354090 838 92) (pin_at 133859 779 84) (pin_at 133851 754 897) (pin_at 133665 745 202) (pin_at 133850 751 114);
Row (pin_at 134400 296 431) (pin_at 134398 13 618) (pin_at 134399 295 108) (pin_at 245692 855 841) (pin_at 134372 586 64) (pin_at 134370 584 799) (pin_at 134302 288 151) (pin_at 134301 106 26) (pin_at 134295 778 559) (pin_at 134294 777 297) (pin_at 353675 838 260) (pin_at 353670 838 90) (pin_at 134296 779 86) (pin_at 134287 754 896) (pin_at 134082 745 203) (pin_at 134286 751 113);
Row (pin_at 134832 296 433) (pin_at 134830 13 627) (pin_at 134831 295 110) (pin_at 245717 855 866) (pin_at 134805 586 61) (pin_at 134804 584 796) (pin_at 134738 288 152) (pin_at 134737 106 27) (pin_at 134731 778 560) (pin_at 134730 777 298) (pin_at 353265 838 258) (pin_at 353261 838 88) (pin_at 134733 779 88) (pin_at 134724 754 895) (pin_at 134518 745 204) (pin_at 134722 751 112);
Row (pin_at 135234 296 435) (pin_at 135232 13 636) (pin_at 135233 295 112) (pin_at 245742 855 891) (pin_at 135210 586 58) (pin_at 135209 584 793) (pin_at 135137 288 153) (pin_at 135135 106 28) (pin_at 135130 778 561) (pin_at 135129 777 299) (pin_at 352831 838 256) (pin_at 352827 838 86) (pin_at 135131 779 90) (pin_at 135122 754 894) (pin_at 134931 745 205) (pin_at 135121 751 111);
Row (pin_at 135615 296 437) (pin_at 135613 13 645) (pin_at 135614 295 114) (pin_at 245767 855 916) (pin_at 135590 586 55) (pin_at 135589 584 790) (pin_at 135523 288 154) (pin_at 135522 106 29) (pin_at 135517 778 562) (pin_at 135516 777 300) (pin_at 352418 838 254) (pin_at 352414 838 84) (pin_at 135518 779 92) (pin_at 135509 754 893) (pin_at 135326 745 206) (pin_at 135508 751 110);
Row (pin_at 136017 296 439) (pin_at 136015 13 654) (pin_at 136016 295 116) (pin_at 245792 855 941) (pin_at 135991 586 52) (pin_at 135990 584 787) (pin_at 135923 288 155) (pin_at 135922 106 30) (pin_at 135916 778 563) (pin_at 135915 777 301) (pin_at 351972 838 252) (pin_at 351967 838 82) (pin_at 135917 779 94) (pin_at 135909 754 892) (pin_at 135722 745 207) (pin_at 135908 751 109);
Row (pin_at 136400 296 441) (pin_at 136398 13 663) (pin_at 136399 295 118) (pin_at 245817 855 966) (pin_at 136374 586 49) (pin_at 136373 584 784) (pin_at 136304 288 156) (pin_at 136303 106 31) (pin_at 136298 778 564) (pin_at 136297 777 302) (pin_at 351519 838 250) (pin_at 351515 838 80) (pin_at 136299 779 96) (pin_at 136290 754 891) (pin_at 136118 745 208) (pin_at 136289 751 108);
Row (pin_at 136839 296 443) (pin_at 136837 13 672) (pin_at 136838 295 120) (pin_at 245842 855 991) (pin_at 136812 586 46) (pin_at 136811 584 781) (pin_at 136737 288 157) (pin_at 136736 106 32) (pin_at 136730 778 565) (pin_at 136729 777 303) (pin_at 351072 838 248) (pin_at 351068 838 78) (pin_at 136731 779 98) (pin_at 136722 754 890) (pin_at 136518 745 209) (pin_at 136721 751 107);
Row (pin_at 137274 296 445) (pin_at 137272 13 681) (pin_at 137273 295 122) (pin_at 245867 855 1016) (pin_at 137249 586 43) (pin_at 137247 584 778) (pin_at 137174 288 158) (pin_at 137173 106 33) (pin_at 137167 778 566) (pin_at 137166 777 304) (pin_at 350613 838 246) (pin_at 350609 838 76) (pin_at 137168 779 100) (pin_at 137160 754 889) (pin_at 136954 745 210) (pin_at 137157 751 106);
Row (pin_at 137676 296 447) (pin_at 137674 13 690) (pin_at 137675 295 124) (pin_at 245892 855 1041) (pin_at 137648 586 40) (pin_at 137647 584 775) (pin_at 137581 288 159) (pin_at 137580 106 34) (pin_at 137575 778 567) (pin_at 137573 777 305) (pin_at 350168 838 244) (pin_at 350164 838 74) (pin_at 137576 779 102) (pin_at 137567 754 888) (pin_at 137384 745 211) (pin_at 137566 751 105);
Row (pin_at 138057 296 449) (pin_at 138055 13 699) (pin_at 138056 295 126) (pin_at 245942 855 1091) (pin_at 138032 586 34) (pin_at 138031 584 769) (pin_at 137966 288 160) (pin_at 137965 106 35) (pin_at 137960 778 568) (pin_at 137959 777 306) (pin_at 349709 838 240) (pin_at 349705 838 70) (pin_at 137961 779 104) (pin_at 137952 754 886) (pin_at 137778 745 212) (pin_at 137951 751 103);
Row (pin_at 138457 296 451) (pin_at 138455 13 708) (pin_at 138456 295 128) (pin_at 245967 855 1116) (pin_at 138432 586 31) (pin_at 138430 584 766) (pin_at 138364 288 161) (pin_at 138363 106 36) (pin_at 138358 778 569) (pin_at 138357 777 307) (pin_at 349284 838 238) (pin_at 349279 838 68) (pin_at 138359 779 106) (pin_at 138351 754 885) (pin_at 138164 745 213) (pin_at 138350 751 102);
Row (pin_at 138842 296 453) (pin_at 138840 13 717) (pin_at 138841 295 130) (pin_at 245992 855 1141) (pin_at 138815 586 28) (pin_at 138814 584 763) (pin_at 138753 288 162) (pin_at 138752 106 37) (pin_at 138747 778 570) (pin_at 138746 777 308) (pin_at 348869 838 236) (pin_at 348865 838 66) (pin_at 138748 779 108) (pin_at 138740 754 884) (pin_at 138565 745 214) (pin_at 138739 751 101);
Row (pin_at 139277 296 455) (pin_at 139274 13 726) (pin_at 139275 295 132) (pin_at 246017 855 1166) (pin_at 139249 586 25) (pin_at 139248 584 760) (pin_at 139173 288 163) (pin_at 139171 106 38) (pin_at 139166 778 571) (pin_at 139165 777 309) (pin_at 348449 838 234) (pin_at 348444 838 64) (pin_at 139167 779 110) (pin_at 139158 754 883) (pin_at 138953 745 215) (pin_at 139157 751 100);
Row (pin_at 139712 296 457) (pin_at 139710 13 735) (pin_at 139711 295 134) (pin_at 246042 855 1191) (pin_at 139683 586 22) (pin_at 139682 584 757) (pin_at 139607 288 164) (pin_at 139606 106 39) (pin_at 139600 778 572) (pin_at 139599 777 310) (pin_at 348057 838 232) (pin_at 348053 838 62) (pin_at 139601 779 112) (pin_at 139592 754 882) (pin_at 139389 745 216) (pin_at 139591 751 99);
Row (pin_at 140112 296 459) (pin_at 140110 13 744) (pin_at 140111 295 136) (pin_at 246067 855 1216) (pin_at 140089 586 19) (pin_at 140088 584 754) (pin_at 140019 288 165) (pin_at 140018 106 40) (pin_at 140013 778 573) (pin_at 140012 777 311) (pin_at 347609 838 230) (pin_at 347605 838 60) (pin_at 140014 779 114) (pin_at 140006 754 881) (pin_at 139823 745 217) (pin_at 140005 751 98);
Row (pin_at 140502 296 461) (pin_at 140500 13 753) (pin_at 140501 295 138) (pin_at 246092 855 1241) (pin_at 140477 586 16) (pin_at 140476 584 751) (pin_at 140414 288 166) (pin_at 140413 106 41) (pin_at 140408 778 574) (pin_at 140407 777 312) (pin_at 347154 838 228) (pin_at 347149 838 58) (pin_at 140409 779 116) (pin_at 140401 754 880) (pin_at 140229 745 218) (pin_at 140400 751 97);
Row (pin_at 140899 296 463) (pin_at 140897 13 762) (pin_at 140898 295 140) (pin_at 246117 855 1266) (pin_at 140874 586 13) (pin_at 140873 584 748) (pin_at 140811 288 167) (pin_at 140810 106 42) (pin_at 140805 778 575) (pin_at 140804 777 313) (pin_at 346714 838 226) (pin_at 346709 838 56) (pin_at 140806 779 118) (pin_at 140797 754 879) (pin_at 140609 745 219) (pin_at 140796 751 96);
Row (pin_at 141283 296 465) (pin_at 141281 13 771) (pin_at 141282 295 142) (pin_at 246142 855 1291) (pin_at 141260 586 10) (pin_at 141259 584 745) (pin_at 141204 288 168) (pin_at 141203 106 43) (pin_at 141198 778 576) (pin_at 141197 777 314) (pin_at 346252 838 224) (pin_at 346248 838 54) (pin_at 141199 779 120) (pin_at 141191 754 878) (pin_at 141007 745 220) (pin_at 141190 751 95);
Row (pin_at 141710 296 467) (pin_at 141708 13 780) (pin_at 141709 295 144) (pin_at 246167 855 1316) (pin_at 141683 586 7) (pin_at 141682 584 742) (pin_at 141608 288 169) (pin_at 141607 106 44) (pin_at 141602 778 577) (pin_at 141599 777 315) (pin_at 345800 838 222) (pin_at 345795 838 52) (pin_at 141603 779 122) (pin_at 141593 754 877) (pin_at 141394 745 221) (pin_at 141592 751 94);
Row (pin_at 142148 296 469) (pin_at 142145 13 789) (pin_at 142147 295 146) (pin_at 246217 855 1366) (pin_at 142119 586 1) (pin_at 142118 584 736) (pin_at 142045 288 170) (pin_at 142044 106 45) (pin_at 142038 778 578) (pin_at 142037 777 316) (pin_at 345346 838 218) (pin_at 345342 838 48) (pin_at 142039 779 124) (pin_at 142030 754 875) (pin_at 141831 745 222) (pin_at 142029 751 92);
Row (pin_at 142554 296 471) (pin_at 142552 13 798) (pin_at 142553 295 148) (pin_at 246242 855 1391) (pin_at 142528 585 883) (pin_at 142526 584 733) (pin_at 142472 288 171) (pin_at 142471 106 46) (pin_at 142466 778 579) (pin_at 142465 777 317) (pin_at 344912 838 216) (pin_at 344908 838 46) (pin_at 142467 779 126) (pin_at 142459 754 874) (pin_at 142267 745 223) (pin_at 142458 751 91);
Row (pin_at 142945 296 473) (pin_at 142943 13 807) (pin_at 142944 295 150) (pin_at 246267 855 1416) (pin_at 142920 585 880) (pin_at 142919 584 730) (pin_at 142865 288 172) (pin_at 142864 106 47) (pin_at 142859 778 580) (pin_at 142858 777 318) (pin_at 344490 838 214) (pin_at 344486 838 44) (pin_at 142860 779 128) (pin_at 142852 754 873) (pin_at 142664 745 224) (pin_at 142851 751 90);
Row (pin_at 143346 296 475) (pin_at 143343 13 816) (pin_at 143344 295 152) (pin_at 246292 855 1441) (pin_at 143320 585 877) (pin_at 143319 584 727) (pin_at 143253 288 173) (pin_at 143252 106 48) (pin_at 143247 778 581) (pin_at 143246 777 319) (pin_at 344064 838 212) (pin_at 344060 838 42) (pin_at 143248 779 130) (pin_at 143239 754 872) (pin_at 143051 745 225) (pin_at 143238 751 89);
Row (pin_at 143736 296 477) (pin_at 143734 13 825) (pin_at 143735 295 154) (pin_at 246317 855 1466) (pin_at 143713 585 874) (pin_at 143712 584 724) (pin_at 143654 288 174) (pin_at 143653 106 49) (pin_at 143647 778 582) (pin_at 143646 777 320) (pin_at 343664 838 210) (pin_at 343660 838 40) (pin_at 143648 779 132) (pin_at 143640 754 871) (pin_at 143450 745 226) (pin_at 143639 751 88);
Row (pin_at 144145 296 479) (pin_at 144143 13 834) (pin_at 144144 295 156) (pin_at 246342 855 1491) (pin_at 144118 585 871) (pin_at 144117 584 721) (pin_at 144043 288 175) (pin_at 144042 106 50) (pin_at 144036 778 583) (pin_at 144035 777 321) (pin_at 343218 838 208) (pin_at 343213 838 38) (pin_at 144037 779 134) (pin_at 144029 754 870) (pin_at 143833 745 227) (pin_at 144027 751 87);
Row (pin_at 144582 296 481) (pin_at 144580 13 843) (pin_at 144581 295 158) (pin_at 246367 855 1516) (pin_at 144555 585 868) (pin_at 144554 584 718) (pin_at 144478 288 176) (pin_at 144477 106 51) (pin_at 144472 778 584) (pin_at 144471 777 322) (pin_at 342787 838 206) (pin_at 342781 838 36) (pin_at 144473 779 136) (pin_at 144464 754 869) (pin_at 144266 745 228) (pin_at 144463 751 86);
Row (pin_at 145002 296 483) (pin_at 145000 13 852) (pin_at 145001 295 160) (pin_at 246392 855 1541) (pin_at 144979 585 865) (pin_at 144978 584 715) (pin_at 144914 288 177) (pin_at 144913 106 52) (pin_at 144907 778 585) (pin_at 144906 777 323) (pin_at 342363 838 204) (pin_at 342358 838 34) (pin_at 144908 779 138) (pin_at 144898 754 868) (pin_at 144702 745 229) (pin_at 144897 751 85);
Row (pin_at 145396 296 485) (pin_at 145394 13 861) (pin_at 145395 295 162) (pin_at 246417 855 1566) (pin_at 145373 585 862) (pin_at 145372 584 712) (pin_at 145317 288 178) (pin_at 145316 106 53) (pin_at 145311 778 586) (pin_at 145310 777 324) (pin_at 341903 838 202) (pin_at 341899 838 32) (pin_at 145312 779 140) (pin_at 145304 754 867) (pin_at 145108 745 230) (pin_at 145303 751 84);
Row (pin_at 145787 296 487) (pin_at 145785 13 870) (pin_at 145786 295 164) (pin_at 246442 855 1591) (pin_at 145761 585 859) (pin_at 145760 584 709) (pin_at 145696 288 179) (pin_at 145695 106 54) (pin_at 145690 778 587) (pin_at 145688 777 325) (pin_at 341461 838 200) (pin_at 341457 838 30) (pin_at 145691 779 142) (pin_at 145682 754 866) (pin_at 145496 745 231) (pin_at 145681 751 83);
Row (pin_at 146185 296 489) (pin_at 146183 13 879) (pin_at 146184 295 166) (pin_at 246492 855 1641) (pin_at 146161 585 853) (pin_at 146160 584 703) (pin_at 146099 288 180) (pin_at 146098 106 55) (pin_at 146091 778 588) (pin_at 146090 777 326) (pin_at 341031 838 196) (pin_at 341021 838 26) (pin_at 146092 779 144) (pin_at 146083 754 864) (pin_at 145892 745 232) (pin_at 146082 751 81);
Row (pin_at 146582 296 491) (pin_at 146580 13 888) (pin_at 146581 295 168) (pin_at 246517 856 7) (pin_at 146554 585 850) (pin_at 146552 584 700) (pin_at 146483 288 181) (pin_at 146482 106 56) (pin_at 146476 778 589) (pin_at 146475 777 327) (pin_at 335710 838 194) (pin_at 335664 838 24) (pin_at 146477 779 146) (pin_at 146469 754 863) (pin_at 146279 745 233) (pin_at 146468 751 80);
Row (pin_at 147018 296 493) (pin_at 147016 13 897) (pin_at 147017 295 170) (pin_at 246542 856 32) (pin_at 146991 585 847) (pin_at 146990 584 697) (pin_at 146921 288 182) (pin_at 146920 106 57) (pin_at 146914 778 590) (pin_at 146913 777 328) (pin_at 331188 838 192) (pin_at 331144 838 22) (pin_at 146916 779 148) (pin_at 146907 754 862) (pin_at 146701 745 234) (pin_at 146905 751 79);
Row (pin_at 147452 296 495) (pin_at 147449 13 906) (pin_at 147450 295 172) (pin_at 246567 856 57) (pin_at 147423 585 835) (pin_at 147422 584 685) (pin_at 147356 288 183) (pin_at 147354 106 58) (pin_at 147349 778 591) (pin_at 147348 777 329) (pin_at 325534 838 186) (pin_at 325491 838 16) (pin_at 147350 779 150) (pin_at 147341 754 858) (pin_at 147138 745 235) (pin_at 147340 751 75);
Row (pin_at 147847 296 497) (pin_at 147845 13 915) (pin_at 147846 295 174) (pin_at 246592 856 82) (pin_at 147824 585 832) (pin_at 147823 584 682) (pin_at 147756 288 184) (pin_at 147755 106 59) (pin_at 147749 778 592) (pin_at 147748 777 330) (pin_at 320030 838 182) (pin_at 319984 838 12) (pin_at 147750 779 152) (pin_at 147741 754 857) (pin_at 147545 745 236) (pin_at 147740 751 74);
Row (pin_at 148232 296 499) (pin_at 148230 13 924) (pin_at 148231 295 176) (pin_at 246617 856 107) (pin_at 148206 585 829) (pin_at 148205 584 679) (pin_at 148140 288 185) (pin_at 148139 106 60) (pin_at 148133 778 593) (pin_at 148132 777 331) (pin_at 314302 838 180) (pin_at 314258 838 10) (pin_at 148134 779 154) (pin_at 148126 754 856) (pin_at 147939 745 237) (pin_at 148125 751 73);
Row (pin_at 148634 296 501) (pin_at 148632 13 933) (pin_at 148633 295 178) (pin_at 246642 856 132) (pin_at 148608 585 826) (pin_at 148607 584 676) (pin_at 148539 288 186) (pin_at 148538 106 61) (pin_at 148533 778 594) (pin_at 148532 777 332) (pin_at 308621 838 178) (pin_at 308577 838 8) (pin_at 148534 779 156) (pin_at 148525 754 855) (pin_at 148339 745 238) (pin_at 148524 751 72);
Row (pin_at 149018 296 503) (pin_at 149016 13 942) (pin_at 149017 295 180) (pin_at 246667 856 157) (pin_at 148993 585 823) (pin_at 148992 584 673) (pin_at 148921 288 187) (pin_at 148920 106 62) (pin_at 148914 778 595) (pin_at 148913 777 333) (pin_at 303123 838 176) (pin_at 303079 838 6) (pin_at 148915 779 158) (pin_at 148907 754 854) (pin_at 148730 745 239) (pin_at 148906 751 71);
Row (pin_at 149454 296 505) (pin_at 149452 13 951) (pin_at 149453 295 182) (pin_at 246692 856 182) (pin_at 149430 585 820) (pin_at 149429 584 670) (pin_at 149356 288 188) (pin_at 149355 106 63) (pin_at 149348 778 596) (pin_at 149347 777 334) (pin_at 297719 838 174) (pin_at 297674 838 4) (pin_at 149349 779 160) (pin_at 149341 754 853) (pin_at 149136 745 240) (pin_at 149339 751 70);
Row (pin_at 149889 296 507) (pin_at 149887 13 960) (pin_at 149888 295 184) (pin_at 246717 856 207) (pin_at 149865 585 817) (pin_at 149864 584 667) (pin_at 149792 288 189) (pin_at 149791 106 64) (pin_at 149786 778 597) (pin_at 149784 777 335) (pin_at 292385 838 172) (pin_at 292340 838 2) (pin_at 149787 779 162) (pin_at 149778 754 852) (pin_at 149574 745 241) (pin_at 149777 751 69);
Row (pin_at 150294 296 509) (pin_at 150292 13 969) (pin_at 150293 295 186) (pin_at 246767 856 257) (pin_at 150267 585 811) (pin_at 150266 584 661) (pin_at 150196 288 190) (pin_at 150195 106 65) (pin_at 150190 778 598) (pin_at 150189 777 336) (pin_at 286966 838 168) (pin_at 286922 837 674) (pin_at 150191 779 164) (pin_at 150183 754 850) (pin_at 149998 745 242) (pin_at 150182 751 67);
Row (pin_at 150674 296 511) (pin_at 150672 13 978) (pin_at 150673 295 188) (pin_at 246792 856 282) (pin_at 150649 585 808) (pin_at 150647 584 658) (pin_at 150583 288 191) (pin_at 150582 106 66) (pin_at 150576 778 599) (pin_at 150575 777 337) (pin_at 281952 838 166) (pin_at 281927 837 672) (pin_at 150577 779 166) (pin_at 150569 754 849) (pin_at 150390 745 243) (pin_at 150568 751 66);
Row (pin_at 151073 296 513) (pin_at 151071 13 987) (pin_at 151072 295 190) (pin_at 246817 856 307) (pin_at 151048 585 805) (pin_at 151047 584 655) (pin_at 150981 288 192) (pin_at 150980 106 67) (pin_at 150974 778 600) (pin_at 150973 777 338) (pin_at 279288 838 164) (pin_at 279259 837 670) (pin_at 150976 779 168) (pin_at 150967 754 848) (pin_at 150780 745 244) (pin_at 150966 751 65);
Row (pin_at 151459 296 515) (pin_at 151456 13 996) (pin_at 151457 295 192) (pin_at 246842 856 332) (pin_at 151433 585 802) (pin_at 151432 584 652) (pin_at 151367 288 193) (pin_at 151366 106 68) (pin_at 151361 778 601) (pin_at 151360 777 339) (pin_at 274042 838 162) (pin_at 273998 837 668) (pin_at 151362 779 170) (pin_at 151354 754 847) (pin_at 151180 745 245) (pin_at 151353 751 64);
Row (pin_at 151894 296 517) (pin_at 151892 13 1005) (pin_at 151893 295 194) (pin_at 246867 856 357) (pin_at 151866 585 799) (pin_at 151865 584 649) (pin_at 151792 288 194) (pin_at 151791 106 69) (pin_at 151785 778 602) (pin_at 151784 777 340) (pin_at 359687 838 160) (pin_at 359638 837 666) (pin_at 151786 779 172) (pin_at 151777 754 846) (pin_at 151572 745 246) (pin_at 151776 751 63);
Row (pin_at 152330 296 519) (pin_at 152328 13 1014) (pin_at 152329 295 196) (pin_at 246892 856 382) (pin_at 152303 586 107) (pin_at 152302 584 843) (pin_at 152227 288 195) (pin_at 152226 106 70) (pin_at 152220 778 603) (pin_at 152219 777 341) (pin_at 355367 838 290) (pin_at 355323 838 120) (pin_at 152221 779 174) (pin_at 152213 754 909) (pin_at 152006 745 247) (pin_at 152211 751 126);
Row (pin_at 152733 296 521) (pin_at 152731 13 1024) (pin_at 152732 295 198) (pin_at 246917 856 407) (pin_at 152706 586 70) (pin_at 152705 584 805) (pin_at 152637 288 196) (pin_at 152636 106 71) (pin_at 152631 778 604) (pin_at 152630 777 342) (pin_at 350942 838 264) (pin_at 350890 838 94) (pin_at 152632 779 176) (pin_at 152624 754 898) (pin_at 152445 745 248) (pin_at 152623 751 115);
Row (pin_at 153131 296 523) (pin_at 153129 13 1033) (pin_at 153130 295 200) (pin_at 246942 856 432) (pin_at 153105 586 37) (pin_at 153104 584 772) (pin_at 153034 288 197) (pin_at 153033 106 72) (pin_at 153027 778 605) (pin_at 153026 777 343) (pin_at 346524 838 242) (pin_at 346492 838 72) (pin_at 153028 779 178) (pin_at 153020 754 887) (pin_at 152846 745 249) (pin_at 153019 751 104);
Row (pin_at 153533 296 525) (pin_at 153531 13 1044) (pin_at 153532 295 202) (pin_at 246967 856 457) (pin_at 153506 586 4) (pin_at 153504 584 739) (pin_at 153436 288 198) (pin_at 153435 106 73) (pin_at 153429 778 606) (pin_at 153428 777 344) (pin_at 342114 838 220) (pin_at 342108 838 50) (pin_at 153430 779 180) (pin_at 153422 754 876) (pin_at 153240 745 250) (pin_at 153420 751 93);
Row (pin_at 153928 296 527) (pin_at 153926 13 1053) (pin_at 153927 295 204) (pin_at 246992 856 482) (pin_at 153904 585 856) (pin_at 153903 584 706) (pin_at 153836 288 199) (pin_at 153835 106 74) (pin_at 153830 778 607) (pin_at 153829 777 345) (pin_at 301417 838 198) (pin_at 300970 838 28) (pin_at 153831 779 182) (pin_at 153823 754 865) (pin_at 153635 745 251) (pin_at 153822 751 82);
Row (pin_at 154334 296 529) (pin_at 154332 13 1062) (pin_at 154333 295 206) (pin_at 247042 856 532) (pin_at 154309 585 814) (pin_at 154308 584 664) (pin_at 154244 288 200) (pin_at 154243 106 75) (pin_at 154238 778 608) (pin_at 154237 777 346) (pin_at 345123 838 170) (pin_at 344758 838 0) (pin_at 154239 779 184) (pin_at 154231 754 851) (pin_at 154039 745 252) (pin_at 154230 751 68);
Row (pin_at 154739 296 531) (pin_at 154737 13 1071) (pin_at 154738 295 208) (pin_at 247067 856 557) (pin_at 154713 585 838) (pin_at 154711 584 688) (pin_at 154645 288 201) (pin_at 154644 106 76) (pin_at 154638 778 609) (pin_at 154637 777 347) (pin_at 335020 838 184) (pin_at 335016 838 14) (pin_at 154639 779 186) (pin_at 154630 754 859) (pin_at 154442 745 253) (pin_at 154629 751 76);
Row (pin_at 155142 296 533) (pin_at 155140 13 1080) (pin_at 155141 295 210) (pin_at 247092 856 582) (pin_at 155115 585 844) (pin_at 155114 584 694) (pin_at 155050 288 202) (pin_at 155049 106 77) (pin_at 155043 778 610) (pin_at 155042 777 348) (pin_at 334567 838 190) (pin_at 334563 838 20) (pin_at 155045 779 188) (pin_at 155036 754 861) (pin_at 154851 745 254) (pin_at 155035 751 78);
Row (pin_at 155598 296 535) (pin_at 155596 13 1089) (pin_at 155597 295 213) (pin_at 247117 856 607) (pin_at 155574 585 841) (pin_at 155573 584 691) (pin_at 155505 288 203) (pin_at 155503 106 78) (pin_at 155498 778 611) (pin_at 155497 777 349) (pin_at 333653 838 188) (pin_at 333649 838 18) (pin_at 155499 779 190) (pin_at 155491 754 860) (pin_at 155264 745 255) (pin_at 155490 751 77)].

Definition route q:=nth (Z.to_nat q) rows (hd (Row (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) ) rows).
Definition mask := Eval vm_compute in map (fun n=>existsb (Z.eqb (Z.of_nat n)) (map Z.of_nat pages)) (seq 0 857).
Definition rp:=L 331950 575 331.
Definition disj l:=VExprBinOp VBinLOr (node 89879) (op l).
Definition hit q:=tap_expr 1 (t rp 64 q).
Definition incoming q:=NpcDeepLdState.drive_in (NpcDeepLdState.route q).
Definition fieldb q l:=
 match ArbBus.field NpcDeepLdRotate.bank q 1 with
 | Some (Some (Tap k 1 None p n)) => (k =? id l) && Nat.eqb p (ReadZero.page l) && Nat.eqb n (idx l)
 | _=>false end.
Definition check f n :=
 let q:=Z.of_nat n in let r:=route q in
 (fieldb q (ready r) &&
 (id (current r)=?LdOwnerRead.ff q 24) &&
 (id (alloc r)=?Stq.id (LdOwnerPins.alloc (LdOwnerPins.route q))) &&
 widthb f (current r) 4 && widthb f (parked r) 1 && widthb f (bad r) 1 &&
 widthb f (flush r) 1 && widthb f (data r) 4 && widthb f (earlier r) 4 && widthb f (alloc r) 1) &&
 (drive f (ready r) 1 (la (op (rdy_eq r)) (op (ok r))) &&
 drive f (rdy_eq r) 1 (VExprBinOp VBinEq (op (current r)) (RV.lit 4 5)) &&
 drive f (ok r) 1 (VExprUniOp VUniNot (op (dead r))) &&
 drive f (dead r) 1 (disj (bad r)) &&
 drive f (wake r) 1 (la (op (parked r)) (op (ok r))) &&
 drive f (kill r) 1 (disj (flush r))) &&
 (drive f (incoming q) 4 (VExprCond (hit q) (RV.lit 4 2) (op (post r))) &&
 drive f (post r) 4 (VExprCond (op (wake r)) (op (data r)) (op (alive r))) &&
 drive f (alive r) 4 (VExprCond (op (kill r)) (RV.lit 4 0) (op (pre r))) &&
 drive f (pre r) 4 (VExprCond (op (alloc r)) (RV.lit 4 1) (op (earlier r)))).
Lemma checked:forallb (check (ResultCheck.cache mask)) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma field q l:fieldb q l=true -> ArbBus.field NpcDeepLdRotate.bank q 1=Some (Some (NpcDeepLdRotate.whole l)).
Proof.
 unfold fieldb. destruct (ArbBus.field _ _ _) as [[[k [|[w|w|]|w] [x|] p n]|]|];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq,!Nat.eqb_eq. intros [[-> ->] ->]. reflexivity.
Qed.
Lemma valid q : 0<=q<64 ->
 let r:=route q in
 ArbBus.field NpcDeepLdRotate.bank q 1=Some (Some (NpcDeepLdRotate.whole (ready r))) /\
 id (current r)=LdOwnerRead.ff q 24 /\
 id (alloc r)=Stq.id (LdOwnerPins.alloc (LdOwnerPins.route q)) /\
 atwidth (current r) 4 /\ atwidth (parked r) 1 /\ atwidth (bad r) 1 /\
 atwidth (flush r) 1 /\ atwidth (data r) 4 /\ atwidth (earlier r) 4 /\ atwidth (alloc r) 1 /\
 drives (ready r) 1 (la (op (rdy_eq r)) (op (ok r))) /\
 drives (rdy_eq r) 1 (VExprBinOp VBinEq (op (current r)) (RV.lit 4 5)) /\
 drives (ok r) 1 (VExprUniOp VUniNot (op (dead r))) /\
 drives (dead r) 1 (disj (bad r)) /\
 drives (wake r) 1 (la (op (parked r)) (op (ok r))) /\
 drives (kill r) 1 (disj (flush r)) /\
 drives (incoming q) 4 (VExprCond (hit q) (RV.lit 4 2) (op (post r))) /\
 drives (post r) 4 (VExprCond (op (wake r)) (op (data r)) (op (alive r))) /\
 drives (alive r) 4 (VExprCond (op (kill r)) (RV.lit 4 0) (op (pre r))) /\
 drives (pre r) 4 (VExprCond (op (alloc r)) (RV.lit 4 1) (op (earlier r))).
Proof.
 intro Q. pose proof (proj1 (forallb_forall _ _) checked (Z.to_nat q) ltac:(apply in_seq;lia)) as W.
 unfold check in W. rewrite Z2Nat.id in W by lia. cbv zeta in W. rewrite !andb_true_iff,!Z.eqb_eq in W.
 destruct W as [[[[[[[[[[[A B] C] D] E] F] G] H] I] J] [[[[[K M] N] O] P] R]] [[[S T] U] V]].
 exact (conj (field _ _ A) (conj (B) (conj (C) (conj (width_ok _ _ _ D) (conj (width_ok _ _ _ E) (conj (width_ok _ _ _ F) (conj (width_ok _ _ _ G) (conj (width_ok _ _ _ H) (conj (width_ok _ _ _ I) (conj (width_ok _ _ _ J) (conj (drive_ok _ _ _ _ K) (conj (drive_ok _ _ _ _ M) (conj (drive_ok _ _ _ _ N) (conj (drive_ok _ _ _ _ O) (conj (drive_ok _ _ _ _ P) (conj (drive_ok _ _ _ _ R) (conj (drive_ok _ _ _ _ S) (conj (drive_ok _ _ _ _ T) (conj (drive_ok _ _ _ _ U) (drive_ok _ _ _ _ V)))))))))))))))))))).
Qed.
End NpcDeepLdGate.
