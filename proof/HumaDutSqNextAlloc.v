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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
From Huma Require Import HumaDutStqHistory HumaDutStoreBus HumaDutStoreDecode
 HumaDutStoreDecodeData HumaDutLoadAddress.
From Huma Require Import HumaDutStqCommit HumaDutStqGates0 HumaDutStqGates1
  HumaDutStqEffects HumaDutLoadHistory HumaDutLoadFetch HumaDutLoadDecode
  HumaDutNpc HumaDutNpcRob HumaDutEdgeRetire.
Import StqTrace StqCommit StqHistory StqWrite.
From Huma Require Import HumaDutStqProtocol HumaDutReadRoute.
Import StqProtocol LoadLogic.
From Huma Require Import HumaDutSqWbd HumaDutSqCursor.
Import SqWbd SqCursor.
From Huma Require Import HumaDutSqGates.
Import SqGates.
From Huma Require Import HumaDutSqPrefix HumaDutCsrIrq HumaDutLdEnable HumaDutRobFlags.
From Huma Require Import HumaDutSqFlush HumaDutUpstream.
From Huma Require Import HumaDutDest HumaDutReclaim.
Import StqUpdate.
From Huma Require Import HumaDutSqNextEntries.
Import SqNextEntries.
From Huma Require Import HumaDutSqNextCert.
Import SqNextCert.
Module SqNextAlloc.
Record port := Port { result146:pin; active146:pin; fresh:pin; payload:pin; held32:pin; ev1:pin; ev2:pin; ev7:pin; ev6:pin }.
Definition ports := [
 Port (Pin 321855 784 217) (Pin 321861 784 39) (Pin 59074 481 930) (Pin 322219 475 292) (Pin 321871 783 166)
      (Pin 321863 297 826) (Pin 321872 743 273) (Pin 321873 782 192) (Pin 321874 619 613);
 Port (Pin 321652 784 216) (Pin 321658 784 38) (Pin 59320 481 931) (Pin 322219 475 292) (Pin 321666 783 165)
      (Pin 321659 297 827) (Pin 321667 743 275) (Pin 321668 782 193) (Pin 321669 619 620);
 Port (Pin 321443 784 215) (Pin 321450 784 37) (Pin 59566 481 932) (Pin 322219 475 292) (Pin 321459 783 164)
      (Pin 321451 297 828) (Pin 321460 743 277) (Pin 321462 782 194) (Pin 321463 619 627);
 Port (Pin 321235 784 214) (Pin 321242 784 36) (Pin 59806 481 933) (Pin 322219 475 292) (Pin 321251 783 163)
      (Pin 321243 297 829) (Pin 321252 743 279) (Pin 321254 782 195) (Pin 321255 619 634);
 Port (Pin 321029 784 213) (Pin 321036 784 35) (Pin 60045 481 934) (Pin 322219 475 292) (Pin 321045 783 162)
      (Pin 321037 297 830) (Pin 321046 743 281) (Pin 321047 782 196) (Pin 321048 619 641);
 Port (Pin 320817 784 212) (Pin 320823 784 34) (Pin 60284 481 935) (Pin 322219 475 292) (Pin 320832 783 161)
      (Pin 320824 297 831) (Pin 320833 743 283) (Pin 320836 782 197) (Pin 320837 619 648);
 Port (Pin 320612 784 211) (Pin 320619 784 33) (Pin 60524 481 936) (Pin 322219 475 292) (Pin 320628 783 160)
      (Pin 320620 297 832) (Pin 320630 743 285) (Pin 320631 782 198) (Pin 320632 619 655);
 Port (Pin 320410 784 210) (Pin 320416 784 32) (Pin 60762 481 937) (Pin 322219 475 292) (Pin 320424 783 159)
      (Pin 320417 297 833) (Pin 320426 743 287) (Pin 320427 782 199) (Pin 320428 619 662);
 Port (Pin 320205 784 209) (Pin 320211 784 31) (Pin 61009 481 938) (Pin 322219 475 292) (Pin 320220 783 158)
      (Pin 320212 297 834) (Pin 320221 743 289) (Pin 320222 782 200) (Pin 320223 619 669);
 Port (Pin 319997 784 208) (Pin 320003 784 30) (Pin 61253 481 939) (Pin 322219 475 292) (Pin 320012 783 157)
      (Pin 320004 297 835) (Pin 320013 743 291) (Pin 320014 782 201) (Pin 320015 619 676);
 Port (Pin 319779 784 207) (Pin 319785 784 29) (Pin 61493 482 0) (Pin 322219 475 292) (Pin 319794 783 156)
      (Pin 319787 297 836) (Pin 319795 743 293) (Pin 319796 782 202) (Pin 319797 619 683);
 Port (Pin 319566 784 206) (Pin 319573 784 28) (Pin 61732 482 1) (Pin 322219 475 292) (Pin 319582 783 155)
      (Pin 319574 297 837) (Pin 319583 743 295) (Pin 319584 782 203) (Pin 319585 619 690);
 Port (Pin 319360 784 205) (Pin 319366 784 27) (Pin 61971 482 2) (Pin 322219 475 292) (Pin 319375 783 154)
      (Pin 319367 297 838) (Pin 319376 743 297) (Pin 319377 782 204) (Pin 319378 619 697);
 Port (Pin 319152 784 204) (Pin 319159 784 26) (Pin 62211 482 3) (Pin 322219 475 292) (Pin 319167 783 153)
      (Pin 319160 297 839) (Pin 319168 743 299) (Pin 319171 782 205) (Pin 319172 619 704);
 Port (Pin 318942 784 203) (Pin 318950 784 25) (Pin 62453 482 4) (Pin 322219 475 292) (Pin 318959 783 152)
      (Pin 318951 297 840) (Pin 318960 743 301) (Pin 318961 782 206) (Pin 318962 619 711);
 Port (Pin 318733 784 202) (Pin 318740 784 24) (Pin 62697 482 5) (Pin 322219 475 292) (Pin 318749 783 151)
      (Pin 318741 297 841) (Pin 318750 743 303) (Pin 318751 782 207) (Pin 318752 619 718);
 Port (Pin 318522 784 201) (Pin 318529 784 23) (Pin 62940 482 6) (Pin 322195 475 295) (Pin 318538 783 150)
      (Pin 318530 297 842) (Pin 318539 743 305) (Pin 318540 782 208) (Pin 318541 619 725);
 Port (Pin 318314 784 200) (Pin 318320 784 22) (Pin 63179 482 7) (Pin 322195 475 295) (Pin 318328 783 149)
      (Pin 318321 297 843) (Pin 318329 743 307) (Pin 318330 782 209) (Pin 318331 619 732);
 Port (Pin 318120 784 199) (Pin 318126 784 21) (Pin 63418 482 8) (Pin 322195 475 295) (Pin 318135 783 148)
      (Pin 318127 297 844) (Pin 318136 743 309) (Pin 318137 782 210) (Pin 318138 619 739);
 Port (Pin 317910 784 198) (Pin 317917 784 20) (Pin 63658 482 9) (Pin 322195 475 295) (Pin 317925 783 147)
      (Pin 317918 297 845) (Pin 317927 743 311) (Pin 317928 782 211) (Pin 317929 619 746);
 Port (Pin 317705 784 197) (Pin 317711 784 19) (Pin 63897 482 10) (Pin 322195 475 295) (Pin 317719 783 146)
      (Pin 317712 297 846) (Pin 317720 743 313) (Pin 317721 782 212) (Pin 317722 619 753);
 Port (Pin 317495 784 196) (Pin 317502 784 18) (Pin 64140 482 11) (Pin 322195 475 295) (Pin 317510 783 145)
      (Pin 317503 297 847) (Pin 317511 743 315) (Pin 317512 782 213) (Pin 317513 619 760);
 Port (Pin 317306 784 195) (Pin 317312 784 17) (Pin 64386 482 12) (Pin 322195 475 295) (Pin 317320 783 144)
      (Pin 317313 297 848) (Pin 317321 743 317) (Pin 317322 782 214) (Pin 317323 619 767);
 Port (Pin 317117 784 194) (Pin 317124 784 16) (Pin 64627 482 13) (Pin 322195 475 295) (Pin 317132 783 143)
      (Pin 317125 297 849) (Pin 317133 743 319) (Pin 317134 782 215) (Pin 317135 619 774);
 Port (Pin 316913 784 193) (Pin 316920 784 15) (Pin 64865 482 14) (Pin 322195 475 295) (Pin 316929 783 142)
      (Pin 316921 297 850) (Pin 316930 743 321) (Pin 316931 782 216) (Pin 316932 619 781);
 Port (Pin 316707 784 192) (Pin 316713 784 14) (Pin 65104 482 15) (Pin 322195 475 295) (Pin 316721 783 141)
      (Pin 316714 297 851) (Pin 316722 743 323) (Pin 316723 782 217) (Pin 316724 619 788);
 Port (Pin 316512 784 191) (Pin 316519 784 13) (Pin 65344 482 16) (Pin 322195 475 295) (Pin 316527 783 140)
      (Pin 316520 297 852) (Pin 316528 743 325) (Pin 316529 782 218) (Pin 316530 619 795);
 Port (Pin 316322 784 190) (Pin 316328 784 12) (Pin 65583 482 17) (Pin 322195 475 295) (Pin 316336 783 139)
      (Pin 316329 297 853) (Pin 316337 743 327) (Pin 316338 782 219) (Pin 316339 619 802);
 Port (Pin 316122 784 189) (Pin 316129 784 11) (Pin 65841 482 18) (Pin 322195 475 295) (Pin 316137 783 138)
      (Pin 316130 297 854) (Pin 316139 743 329) (Pin 316140 782 220) (Pin 316141 619 809);
 Port (Pin 315916 784 188) (Pin 315923 784 10) (Pin 66091 482 19) (Pin 322195 475 295) (Pin 315932 783 137)
      (Pin 315924 297 855) (Pin 315933 743 331) (Pin 315934 782 221) (Pin 315936 619 816);
 Port (Pin 315707 784 187) (Pin 315714 784 9) (Pin 66337 482 20) (Pin 322195 475 295) (Pin 315723 783 136)
      (Pin 315715 297 856) (Pin 315724 743 333) (Pin 315725 782 222) (Pin 315727 619 823);
 Port (Pin 315498 784 186) (Pin 315506 784 8) (Pin 66575 482 21) (Pin 322195 475 295) (Pin 315515 783 135)
      (Pin 315507 297 857) (Pin 315516 743 335) (Pin 315517 782 223) (Pin 315519 619 830);
 Port (Pin 315289 784 185) (Pin 315296 784 7) (Pin 66819 482 22) (Pin 322171 475 298) (Pin 315304 783 134)
      (Pin 315297 297 858) (Pin 315305 743 337) (Pin 315307 782 224) (Pin 315308 619 837);
 Port (Pin 315078 784 184) (Pin 315084 784 6) (Pin 67066 482 23) (Pin 322171 475 298) (Pin 315093 783 133)
      (Pin 315085 297 859) (Pin 315094 743 339) (Pin 315095 782 225) (Pin 315096 619 844);
 Port (Pin 314872 784 183) (Pin 314879 784 5) (Pin 67312 482 24) (Pin 322171 475 298) (Pin 314888 783 132)
      (Pin 314880 297 860) (Pin 314889 743 341) (Pin 314890 782 226) (Pin 314891 619 851);
 Port (Pin 314665 784 182) (Pin 314672 784 4) (Pin 67558 482 25) (Pin 322171 475 298) (Pin 314681 783 131)
      (Pin 314673 297 861) (Pin 314682 743 343) (Pin 314685 782 227) (Pin 314686 619 858);
 Port (Pin 314456 784 181) (Pin 314464 784 3) (Pin 67804 482 26) (Pin 322171 475 298) (Pin 314472 783 130)
      (Pin 314465 297 862) (Pin 314474 743 345) (Pin 314475 782 228) (Pin 314476 619 865);
 Port (Pin 314239 784 180) (Pin 314249 784 2) (Pin 68050 482 27) (Pin 322171 475 298) (Pin 314261 783 129)
      (Pin 314250 297 863) (Pin 314262 743 347) (Pin 314263 782 229) (Pin 314264 619 872);
 Port (Pin 314027 784 179) (Pin 314033 784 1) (Pin 68296 482 28) (Pin 322171 475 298) (Pin 314042 783 128)
      (Pin 314035 297 864) (Pin 314044 743 349) (Pin 314045 782 230) (Pin 314046 619 879);
 Port (Pin 313818 784 178) (Pin 313825 784 0) (Pin 68542 482 29) (Pin 322171 475 298) (Pin 313834 783 127)
      (Pin 313826 297 865) (Pin 313835 743 351) (Pin 313836 782 231) (Pin 313837 619 886);
 Port (Pin 313611 784 177) (Pin 313617 783 307) (Pin 68786 482 30) (Pin 322171 475 298) (Pin 313626 783 126)
      (Pin 313618 297 866) (Pin 313627 743 353) (Pin 313628 782 232) (Pin 313629 619 893);
 Port (Pin 313404 784 176) (Pin 313411 783 306) (Pin 69033 482 31) (Pin 322171 475 298) (Pin 313419 783 125)
      (Pin 313412 297 867) (Pin 313420 743 355) (Pin 313421 782 233) (Pin 313423 619 900);
 Port (Pin 313193 784 175) (Pin 313200 783 305) (Pin 69279 482 32) (Pin 322171 475 298) (Pin 313209 783 124)
      (Pin 313201 297 868) (Pin 313210 743 357) (Pin 313211 782 234) (Pin 313212 619 907);
 Port (Pin 312983 784 174) (Pin 312990 783 304) (Pin 69523 482 33) (Pin 322171 475 298) (Pin 312999 783 123)
      (Pin 312991 297 869) (Pin 313000 743 359) (Pin 313001 782 235) (Pin 313002 619 914);
 Port (Pin 312769 784 173) (Pin 312776 783 303) (Pin 69770 482 34) (Pin 322171 475 298) (Pin 312784 783 122)
      (Pin 312777 297 870) (Pin 312785 743 361) (Pin 312787 782 236) (Pin 312788 619 921);
 Port (Pin 312561 784 172) (Pin 312567 783 302) (Pin 70016 482 35) (Pin 322171 475 298) (Pin 312578 783 121)
      (Pin 312568 297 871) (Pin 312579 743 363) (Pin 312580 782 237) (Pin 312581 619 928);
 Port (Pin 312358 784 171) (Pin 312364 783 301) (Pin 70262 482 36) (Pin 322171 475 298) (Pin 312373 783 120)
      (Pin 312365 297 872) (Pin 312374 743 365) (Pin 312375 782 238) (Pin 312376 619 935);
 Port (Pin 312148 784 170) (Pin 312154 783 300) (Pin 70508 482 37) (Pin 322171 475 298) (Pin 312163 783 119)
      (Pin 312155 297 873) (Pin 312164 743 367) (Pin 312165 782 239) (Pin 312166 619 942);
 Port (Pin 311941 784 169) (Pin 311948 783 299) (Pin 70752 482 38) (Pin 322147 475 301) (Pin 311957 783 118)
      (Pin 311949 297 874) (Pin 311958 743 369) (Pin 311959 782 240) (Pin 311960 619 949);
 Port (Pin 311742 784 168) (Pin 311748 783 298) (Pin 70998 482 39) (Pin 322147 475 301) (Pin 311756 783 117)
      (Pin 311749 297 875) (Pin 311757 743 371) (Pin 311758 782 241) (Pin 311759 619 956);
 Port (Pin 311554 784 167) (Pin 311560 783 297) (Pin 71244 482 40) (Pin 322147 475 301) (Pin 311568 783 116)
      (Pin 311561 297 876) (Pin 311569 743 373) (Pin 311570 782 242) (Pin 311571 619 963);
 Port (Pin 311360 784 166) (Pin 311367 783 296) (Pin 71490 482 41) (Pin 322147 475 301) (Pin 311376 783 115)
      (Pin 311368 297 877) (Pin 311377 743 375) (Pin 311378 782 243) (Pin 311379 619 970);
 Port (Pin 311150 784 165) (Pin 311156 783 295) (Pin 71736 482 42) (Pin 322147 475 301) (Pin 311165 783 114)
      (Pin 311157 297 878) (Pin 311166 743 377) (Pin 311168 782 244) (Pin 311169 619 977);
 Port (Pin 310949 784 164) (Pin 310955 783 294) (Pin 71982 482 43) (Pin 322147 475 301) (Pin 310963 783 113)
      (Pin 310956 297 879) (Pin 310964 743 379) (Pin 310965 782 245) (Pin 310966 619 984);
 Port (Pin 310758 784 163) (Pin 310764 783 293) (Pin 72228 482 44) (Pin 322147 475 301) (Pin 310772 783 112)
      (Pin 310765 297 880) (Pin 310773 743 381) (Pin 310774 782 246) (Pin 310775 619 991);
 Port (Pin 310568 784 162) (Pin 310574 783 292) (Pin 72474 482 45) (Pin 322147 475 301) (Pin 310582 783 111)
      (Pin 310575 297 881) (Pin 310583 743 383) (Pin 310584 782 247) (Pin 310585 619 998);
 Port (Pin 310366 784 161) (Pin 310372 783 291) (Pin 72714 482 46) (Pin 322147 475 301) (Pin 310381 783 110)
      (Pin 310373 297 882) (Pin 310383 743 385) (Pin 310384 782 248) (Pin 310385 619 1005);
 Port (Pin 310154 784 160) (Pin 310161 783 290) (Pin 72952 482 47) (Pin 322147 475 301) (Pin 310170 783 109)
      (Pin 310162 297 883) (Pin 310173 743 387) (Pin 310174 782 249) (Pin 310175 620 6);
 Port (Pin 309945 784 159) (Pin 309951 783 289) (Pin 73197 482 48) (Pin 322147 475 301) (Pin 309959 783 108)
      (Pin 309952 297 884) (Pin 309961 743 389) (Pin 309962 782 250) (Pin 309963 620 13);
 Port (Pin 309732 784 158) (Pin 309738 783 288) (Pin 73438 482 49) (Pin 322147 475 301) (Pin 309747 783 107)
      (Pin 309740 297 885) (Pin 309749 743 391) (Pin 309750 782 251) (Pin 309751 620 20);
 Port (Pin 309527 784 157) (Pin 309533 783 287) (Pin 73675 482 50) (Pin 322147 475 301) (Pin 309542 783 106)
      (Pin 309535 297 886) (Pin 309543 743 393) (Pin 309544 782 252) (Pin 309545 620 27);
 Port (Pin 309315 784 156) (Pin 309321 783 286) (Pin 73919 482 51) (Pin 322147 475 301) (Pin 309329 783 105)
      (Pin 309322 297 887) (Pin 309330 743 395) (Pin 309331 782 253) (Pin 309332 620 34);
 Port (Pin 309112 784 155) (Pin 309119 783 285) (Pin 74161 482 52) (Pin 322147 475 301) (Pin 309127 783 104)
      (Pin 309120 297 888) (Pin 309128 743 397) (Pin 309129 782 254) (Pin 309130 620 41);
 Port (Pin 308905 784 154) (Pin 308911 783 284) (Pin 74407 482 53) (Pin 322147 475 301) (Pin 308920 783 103)
      (Pin 308912 297 889) (Pin 308921 743 399) (Pin 308922 782 255) (Pin 308923 620 48);
 Port (Pin 308694 784 153) (Pin 308701 783 283) (Pin 74651 482 54) (Pin 322123 475 304) (Pin 308710 783 102)
      (Pin 308702 297 890) (Pin 308711 743 401) (Pin 308713 782 256) (Pin 308714 620 55);
 Port (Pin 308478 784 152) (Pin 308486 783 282) (Pin 74888 482 55) (Pin 322123 475 304) (Pin 308495 783 101)
      (Pin 308487 297 891) (Pin 308496 743 403) (Pin 308497 782 257) (Pin 308498 620 62);
 Port (Pin 308264 784 151) (Pin 308271 783 281) (Pin 75129 482 56) (Pin 322123 475 304) (Pin 308280 783 100)
      (Pin 308272 297 892) (Pin 308281 743 405) (Pin 308282 782 258) (Pin 308283 620 69);
 Port (Pin 308057 784 150) (Pin 308063 783 280) (Pin 75369 482 57) (Pin 322123 475 304) (Pin 308072 783 99)
      (Pin 308064 297 893) (Pin 308074 743 407) (Pin 308075 782 259) (Pin 308076 620 76);
 Port (Pin 307848 784 149) (Pin 307854 783 279) (Pin 75608 482 58) (Pin 322123 475 304) (Pin 307863 783 98)
      (Pin 307855 297 894) (Pin 307864 743 409) (Pin 307865 782 260) (Pin 307866 620 83);
 Port (Pin 307640 784 148) (Pin 307646 783 278) (Pin 75852 482 59) (Pin 322123 475 304) (Pin 307655 783 97)
      (Pin 307648 297 895) (Pin 307656 743 411) (Pin 307657 782 261) (Pin 307659 620 90);
 Port (Pin 307433 784 147) (Pin 307440 783 277) (Pin 76098 482 60) (Pin 322123 475 304) (Pin 307449 783 96)
      (Pin 307441 297 896) (Pin 307450 743 413) (Pin 307451 782 262) (Pin 307452 620 97);
 Port (Pin 307223 784 146) (Pin 307230 783 276) (Pin 76331 482 61) (Pin 322123 475 304) (Pin 307239 783 95)
      (Pin 307231 297 897) (Pin 307240 743 415) (Pin 307241 782 263) (Pin 307242 620 104);
 Port (Pin 307010 784 145) (Pin 307016 783 275) (Pin 76571 482 62) (Pin 322123 475 304) (Pin 307025 783 94)
      (Pin 307017 297 898) (Pin 307026 743 417) (Pin 307027 782 264) (Pin 307028 620 111);
 Port (Pin 306816 784 144) (Pin 306822 783 274) (Pin 76802 482 63) (Pin 322123 475 304) (Pin 306830 783 93)
      (Pin 306823 297 899) (Pin 306831 743 419) (Pin 306832 782 265) (Pin 306833 620 118);
 Port (Pin 306607 784 143) (Pin 306614 783 273) (Pin 77037 482 64) (Pin 322123 475 304) (Pin 306623 783 92)
      (Pin 306615 297 900) (Pin 306624 743 421) (Pin 306626 782 266) (Pin 306627 620 125);
 Port (Pin 306403 784 142) (Pin 306410 783 272) (Pin 77271 482 65) (Pin 322123 475 304) (Pin 306419 783 91)
      (Pin 306411 297 901) (Pin 306420 743 423) (Pin 306421 782 267) (Pin 306422 620 132);
 Port (Pin 306201 784 141) (Pin 306207 783 271) (Pin 77505 482 66) (Pin 322123 475 304) (Pin 306215 783 90)
      (Pin 306208 297 902) (Pin 306216 743 425) (Pin 306217 782 268) (Pin 306218 620 139);
 Port (Pin 306012 784 140) (Pin 306018 783 270) (Pin 77739 482 67) (Pin 322123 475 304) (Pin 306026 783 89)
      (Pin 306019 297 903) (Pin 306027 743 427) (Pin 306028 782 269) (Pin 306029 620 146);
 Port (Pin 305818 784 139) (Pin 305824 783 269) (Pin 77972 482 68) (Pin 322123 475 304) (Pin 305832 783 88)
      (Pin 305825 297 904) (Pin 305833 743 429) (Pin 305834 782 270) (Pin 305835 620 153);
 Port (Pin 305609 784 138) (Pin 305615 783 268) (Pin 78204 482 69) (Pin 322123 475 304) (Pin 305624 783 87)
      (Pin 305617 297 905) (Pin 305626 743 431) (Pin 305627 782 271) (Pin 305628 620 160);
 Port (Pin 305408 784 137) (Pin 305414 783 267) (Pin 78436 482 70) (Pin 322099 475 307) (Pin 305424 783 86)
      (Pin 305416 297 906) (Pin 305425 743 433) (Pin 305426 782 272) (Pin 305427 620 167);
 Port (Pin 305219 784 136) (Pin 305225 783 266) (Pin 78667 482 71) (Pin 322099 475 307) (Pin 305233 783 85)
      (Pin 305226 297 907) (Pin 305234 743 435) (Pin 305235 782 273) (Pin 305236 620 174);
 Port (Pin 305030 784 135) (Pin 305036 783 265) (Pin 78902 482 72) (Pin 322099 475 307) (Pin 305044 783 84)
      (Pin 305037 297 908) (Pin 305045 743 437) (Pin 305046 782 274) (Pin 305047 620 181);
 Port (Pin 304829 784 134) (Pin 304836 783 264) (Pin 79136 482 73) (Pin 322099 475 307) (Pin 304845 783 83)
      (Pin 304837 297 909) (Pin 304846 743 439) (Pin 304847 782 275) (Pin 304848 620 188);
 Port (Pin 304618 784 133) (Pin 304625 783 263) (Pin 79371 482 74) (Pin 322099 475 307) (Pin 304635 783 82)
      (Pin 304626 297 910) (Pin 304636 743 441) (Pin 304637 782 276) (Pin 304638 620 195);
 Port (Pin 304406 784 132) (Pin 304413 783 262) (Pin 79614 482 75) (Pin 322099 475 307) (Pin 304422 783 81)
      (Pin 304414 297 911) (Pin 304423 743 443) (Pin 304424 782 277) (Pin 304425 620 202);
 Port (Pin 304197 784 131) (Pin 304204 783 261) (Pin 79858 482 76) (Pin 322099 475 307) (Pin 304213 783 80)
      (Pin 304205 297 912) (Pin 304214 743 445) (Pin 304215 782 278) (Pin 304216 620 209);
 Port (Pin 303990 784 130) (Pin 303996 783 260) (Pin 80099 482 77) (Pin 322099 475 307) (Pin 304005 783 79)
      (Pin 303997 297 913) (Pin 304007 743 447) (Pin 304008 782 279) (Pin 304009 620 216);
 Port (Pin 303778 784 129) (Pin 303785 783 259) (Pin 80341 482 78) (Pin 322099 475 307) (Pin 303794 783 78)
      (Pin 303786 297 914) (Pin 303795 743 449) (Pin 303796 782 280) (Pin 303798 620 223);
 Port (Pin 303574 784 128) (Pin 303581 783 258) (Pin 80583 482 79) (Pin 322099 475 307) (Pin 303591 783 77)
      (Pin 303582 297 915) (Pin 303592 743 451) (Pin 303593 782 281) (Pin 303594 620 230);
 Port (Pin 303370 784 127) (Pin 303377 783 257) (Pin 80824 482 80) (Pin 322099 475 307) (Pin 303385 783 76)
      (Pin 303378 297 916) (Pin 303386 743 453) (Pin 303387 782 282) (Pin 303389 620 237);
 Port (Pin 303160 784 126) (Pin 303166 783 256) (Pin 81065 482 81) (Pin 322099 475 307) (Pin 303175 783 75)
      (Pin 303167 297 917) (Pin 303176 743 455) (Pin 303177 782 283) (Pin 303178 620 244);
 Port (Pin 302943 784 125) (Pin 302950 783 255) (Pin 81309 482 82) (Pin 322099 475 307) (Pin 302958 783 74)
      (Pin 302951 297 918) (Pin 302959 743 457) (Pin 302960 782 284) (Pin 302961 620 251);
 Port (Pin 302729 784 124) (Pin 302736 783 254) (Pin 81553 482 83) (Pin 322099 475 307) (Pin 302745 783 73)
      (Pin 302737 297 919) (Pin 302746 743 459) (Pin 302747 782 285) (Pin 302748 620 258);
 Port (Pin 302521 784 123) (Pin 302527 783 253) (Pin 81797 482 84) (Pin 322099 475 307) (Pin 302537 783 72)
      (Pin 302528 297 920) (Pin 302538 743 461) (Pin 302540 782 286) (Pin 302541 620 265);
 Port (Pin 302313 784 122) (Pin 302320 783 252) (Pin 82041 482 85) (Pin 322099 475 307) (Pin 302328 783 71)
      (Pin 302321 297 921) (Pin 302329 743 463) (Pin 302331 782 287) (Pin 302332 620 272);
 Port (Pin 302102 784 121) (Pin 302109 783 251) (Pin 82282 482 86) (Pin 322074 475 310) (Pin 302118 783 70)
      (Pin 302110 297 922) (Pin 302119 743 465) (Pin 302120 782 288) (Pin 302121 620 279);
 Port (Pin 301893 784 120) (Pin 301900 783 250) (Pin 82523 482 87) (Pin 322074 475 310) (Pin 301909 783 69)
      (Pin 301901 297 923) (Pin 301910 743 467) (Pin 301911 782 289) (Pin 301912 620 286);
 Port (Pin 301680 784 119) (Pin 301687 783 249) (Pin 82767 482 88) (Pin 322074 475 310) (Pin 301695 783 68)
      (Pin 301688 297 924) (Pin 301697 743 469) (Pin 301698 782 290) (Pin 301699 620 293);
 Port (Pin 301479 784 118) (Pin 301485 783 248) (Pin 83012 482 89) (Pin 322074 475 310) (Pin 301493 783 67)
      (Pin 301486 297 925) (Pin 301494 743 471) (Pin 301495 782 291) (Pin 301496 620 300);
 Port (Pin 301276 784 117) (Pin 301282 783 247) (Pin 83256 482 90) (Pin 322074 475 310) (Pin 301292 783 66)
      (Pin 301284 297 926) (Pin 301293 743 473) (Pin 301294 782 292) (Pin 301295 620 307);
 Port (Pin 301071 784 116) (Pin 301077 783 246) (Pin 83501 482 91) (Pin 322074 475 310) (Pin 301086 783 65)
      (Pin 301078 297 927) (Pin 301087 743 475) (Pin 301088 782 293) (Pin 301089 620 314);
 Port (Pin 300857 784 115) (Pin 300863 783 245) (Pin 83746 482 92) (Pin 322074 475 310) (Pin 300871 783 64)
      (Pin 300864 297 928) (Pin 300872 743 477) (Pin 300873 782 294) (Pin 300874 620 321);
 Port (Pin 300667 784 114) (Pin 300673 783 244) (Pin 83999 482 93) (Pin 322074 475 310) (Pin 300681 783 63)
      (Pin 300674 297 929) (Pin 300682 743 479) (Pin 300683 782 295) (Pin 300684 620 328);
 Port (Pin 300475 784 113) (Pin 300482 783 243) (Pin 84242 482 94) (Pin 322074 475 310) (Pin 300491 783 62)
      (Pin 300483 297 930) (Pin 300492 743 481) (Pin 300493 782 296) (Pin 300494 620 335);
 Port (Pin 300270 784 112) (Pin 300277 783 242) (Pin 84487 482 95) (Pin 322074 475 310) (Pin 300286 783 61)
      (Pin 300278 297 931) (Pin 300287 743 483) (Pin 300289 782 297) (Pin 300290 620 342);
 Port (Pin 300066 784 111) (Pin 300072 783 241) (Pin 84729 482 96) (Pin 322074 475 310) (Pin 300080 783 60)
      (Pin 300073 297 932) (Pin 300081 743 485) (Pin 300082 782 298) (Pin 300083 620 349);
 Port (Pin 299872 784 110) (Pin 299878 783 240) (Pin 84974 482 97) (Pin 322074 475 310) (Pin 299886 783 59)
      (Pin 299879 297 933) (Pin 299887 743 487) (Pin 299888 782 299) (Pin 299889 620 356);
 Port (Pin 299682 784 109) (Pin 299688 783 239) (Pin 85217 482 98) (Pin 322074 475 310) (Pin 299696 783 58)
      (Pin 299689 297 934) (Pin 299697 743 489) (Pin 299698 782 300) (Pin 299699 620 363);
 Port (Pin 299483 784 108) (Pin 299489 783 238) (Pin 85461 482 99) (Pin 322074 475 310) (Pin 299498 783 57)
      (Pin 299491 297 935) (Pin 299499 743 491) (Pin 299500 782 301) (Pin 299502 620 370);
 Port (Pin 299277 784 107) (Pin 299283 783 237) (Pin 85705 482 100) (Pin 322074 475 310) (Pin 299293 783 56)
      (Pin 299285 297 936) (Pin 299294 743 493) (Pin 299295 782 302) (Pin 299296 620 377);
 Port (Pin 299066 784 106) (Pin 299073 783 236) (Pin 85949 482 101) (Pin 322074 475 310) (Pin 299083 783 55)
      (Pin 299074 297 937) (Pin 299084 743 495) (Pin 299085 782 303) (Pin 299086 620 384);
 Port (Pin 298855 784 105) (Pin 298862 783 235) (Pin 86193 482 102) (Pin 322050 475 313) (Pin 298871 783 54)
      (Pin 298863 297 938) (Pin 298872 743 497) (Pin 298873 782 304) (Pin 298874 620 391);
 Port (Pin 298643 784 104) (Pin 298650 783 234) (Pin 86437 482 103) (Pin 322050 475 313) (Pin 298659 783 53)
      (Pin 298651 297 939) (Pin 298660 743 499) (Pin 298662 782 305) (Pin 298663 620 398);
 Port (Pin 298434 784 103) (Pin 298440 783 233) (Pin 86679 482 104) (Pin 322050 475 313) (Pin 298448 783 52)
      (Pin 298441 297 940) (Pin 298449 743 501) (Pin 298451 782 306) (Pin 298452 620 405);
 Port (Pin 298228 784 102) (Pin 298235 783 232) (Pin 86923 482 105) (Pin 322050 475 313) (Pin 298244 783 51)
      (Pin 298236 297 941) (Pin 298245 743 503) (Pin 298246 782 307) (Pin 298247 620 412);
 Port (Pin 298022 784 101) (Pin 298029 783 231) (Pin 87167 482 106) (Pin 322050 475 313) (Pin 298038 783 50)
      (Pin 298030 297 942) (Pin 298039 743 505) (Pin 298040 782 308) (Pin 298041 620 419);
 Port (Pin 297813 784 100) (Pin 297820 783 230) (Pin 87411 482 107) (Pin 322050 475 313) (Pin 297828 783 49)
      (Pin 297821 297 943) (Pin 297829 743 507) (Pin 297830 782 309) (Pin 297831 620 426);
 Port (Pin 297597 784 99) (Pin 297603 783 229) (Pin 87656 482 108) (Pin 322050 475 313) (Pin 297612 783 48)
      (Pin 297604 297 944) (Pin 297613 743 509) (Pin 297614 782 310) (Pin 297615 620 433);
 Port (Pin 297384 784 98) (Pin 297390 783 228) (Pin 87899 482 109) (Pin 322050 475 313) (Pin 297399 783 47)
      (Pin 297392 297 945) (Pin 297401 743 511) (Pin 297402 782 311) (Pin 297403 620 440);
 Port (Pin 297175 784 97) (Pin 297182 783 227) (Pin 88143 482 110) (Pin 322050 475 313) (Pin 297191 783 46)
      (Pin 297183 297 946) (Pin 297192 743 513) (Pin 297193 782 312) (Pin 297194 620 447);
 Port (Pin 296966 784 96) (Pin 296974 783 226) (Pin 88387 482 111) (Pin 322050 475 313) (Pin 296983 783 45)
      (Pin 296975 297 947) (Pin 296984 743 515) (Pin 296985 782 313) (Pin 296986 620 454);
 Port (Pin 296758 784 95) (Pin 296764 783 225) (Pin 88630 482 112) (Pin 322050 475 313) (Pin 296773 783 44)
      (Pin 296765 297 948) (Pin 296774 743 517) (Pin 296775 782 314) (Pin 296776 620 461);
 Port (Pin 296548 784 94) (Pin 296555 783 224) (Pin 88873 482 113) (Pin 322050 475 313) (Pin 296563 783 43)
      (Pin 296556 297 949) (Pin 296564 743 519) (Pin 296566 782 315) (Pin 296567 620 468);
 Port (Pin 296335 784 93) (Pin 296342 783 223) (Pin 89117 482 114) (Pin 322050 475 313) (Pin 296350 783 42)
      (Pin 296343 297 950) (Pin 296351 743 521) (Pin 296353 782 316) (Pin 296354 620 475);
 Port (Pin 296128 784 92) (Pin 296134 783 222) (Pin 89361 482 115) (Pin 322050 475 313) (Pin 296142 783 41)
      (Pin 296135 297 951) (Pin 296143 743 523) (Pin 296144 782 317) (Pin 296145 620 482);
 Port (Pin 295930 784 91) (Pin 295937 783 221) (Pin 89605 482 116) (Pin 322050 475 313) (Pin 295945 783 40)
      (Pin 295938 297 952) (Pin 295947 743 525) (Pin 295948 782 318) (Pin 295949 620 489);
 Port (Pin 295723 784 90) (Pin 295730 783 220) (Pin 89867 482 117) (Pin 322050 475 313) (Pin 295739 783 39)
      (Pin 295731 297 953) (Pin 295740 743 527) (Pin 295741 782 319) (Pin 295742 620 496)].
Definition route b l := nth (16*b+l) ports (Port (Pin 0 0 0) (Pin 0 0 0) (Pin 0 0 0) (Pin 0 0 0) (Pin 0 0 0) (Pin 0 0 0) (Pin 0 0 0) (Pin 0 0 0) (Pin 0 0 0)).
Definition cache :=
 let b297 := bank 297 in
 let b475 := bank 475 in
 let b481 := bank 481 in
 let b482 := bank 482 in
 let b619 := bank 619 in
 let b620 := bank 620 in
 let b743 := bank 743 in
 let b782 := bank 782 in
 let b783 := bank 783 in
 let b784 := bank 784 in
 let b863 := bank 863 in
 let b864 := bank 864 in
 let b865 := bank 865 in
 fun p n => nth_error (
  if Z.of_nat p =? 297 then b297 else
  if Z.of_nat p =? 475 then b475 else
  if Z.of_nat p =? 481 then b481 else
  if Z.of_nat p =? 482 then b482 else
  if Z.of_nat p =? 619 then b619 else
  if Z.of_nat p =? 620 then b620 else
  if Z.of_nat p =? 743 then b743 else
  if Z.of_nat p =? 782 then b782 else
  if Z.of_nat p =? 783 then b783 else
  if Z.of_nat p =? 784 then b784 else
  if Z.of_nat p =? 863 then b863 else
  if Z.of_nat p =? 864 then b864 else
  if Z.of_nat p =? 865 then b865 else
  bank p) n.
Definition old u t :=
(Cat (Cat (Cat (Leaf (id (held32 t)) 32)
  (Leaf (u + 1) 6))
  (Cat (Cat (Leaf (u + 25) 6) (Leaf (u + 4) 7))
  (Cat (Leaf (u + 18) 7) (Leaf (u + 16) 1))))
  (Cat (Cat (Cat (Cat (Leaf (u + 3) 1) (Leaf (u + 2) 1)) (Cat (Leaf (u + 9) 6) (Leaf (u + 11) 3)))
  (Cat (Cat (Leaf (id (ev1 t)) 1) (Leaf (id (ev2 t)) 2))
  (Cat (Leaf (u + 12) 7)
  (Leaf (u + 14) 32))))
  (Cat (Cat (Cat (Leaf (u + 24) 7) (Leaf (u + 23) 1))
  (Cat (Leaf (u + 27) 6) (Leaf (u + 26) 1)))
  (Cat (Cat (Leaf (id (ev7 t)) 7) (Leaf (u + 8) 1))
  (Cat (Leaf (id (ev6 t)) 6) (Leaf (u + 15) 5)))))).
Lemma cached p n : cache p n = row_at cells p n.
Proof.
  unfold cache. enough (forall p, nth_error (bank p) n = row_at cells p n) as T.
  { repeat match goal with
    | |- context[if Z.of_nat p =? ?k then _ else _] =>
      destruct (Z.of_nat p =? k) eqn:?; [replace p with (Z.to_nat k) by
        (match goal with E : (Z.of_nat p =? k) = true |- _ => apply Z.eqb_eq in E;rewrite <- E,Nat2Z.id;reflexivity end);apply T|]
    end. apply T. }
  clear p. intro p. unfold bank,row_at. destruct (nth_error cells p) as [s|];[destruct (RV.decode s)|];
    try reflexivity;destruct n;reflexivity.
Qed.
Definition cell k := if k <? 257568 then Pin k 863 (Z.to_nat (k-256082))
 else if k <? 259059 then Pin k 864 (Z.to_nat (k-257568)) else Pin k 865 (Z.to_nat (k-259059)).
Definition which t k :=
 if k =? id (held32 t) then held32 t else
 if k =? id (ev1 t) then ev1 t else if k =? id (ev2 t) then ev2 t else
 if k =? id (ev7 t) then ev7 t else if k =? id (ev6 t) then ev6 t else cell k.
Definition seen f p k w :=
 match f (pg p) (ix p) with
 | Some (RV.Eqn j u _ None _) => (j =? k) && (u =? w) && (0 <? w)
 | _ => false end.
Fixpoint well f t tr := match tr with
 | Leaf k w => seen f (which t k) k w
 | Cat x y => well f t x && well f t y && (StqPack.size y <? 2^32) end.
Definition mux146 f p c x y :=
 match f (pg p) (ix p) with
 | Some (RV.Eqn k w false None (VExprBinOp VBinBAnd (VExprCast m (VExprCond a b d)) z)) =>
   (k =? id p) && (w =? 146) && same m (RV.num 146) && same a c && same b x &&
   same d y && same z (RV.lit 146 (2^146-1))
 | _ => false end.
Definition latch f t k o w := let p := cell k in
 match f (pg p) (ix p) with
 | Some (RV.Eqn j u true None x) => (j =? k) && (u =? w) &&
   same x (RV.resize w (slice (result146 t) 146 o w))
 | _ => false end.
Definition inspect f b l :=
 let t := route b l in let u := start b l in
 well f t (old u t) &&
 seen f (fresh t) (id (fresh t)) 1 && seen f (payload t) (id (payload t)) 146 &&
 mux146 f (active146 t) (ref (fresh t)) (ref (payload t)) (StqPack.expr (old u t)) &&
 mux146 f (result146 t) (node 2) (ref (active146 t)) (RV.lit 146 0) &&
 latch f t (u+15) 0 5 && latch f t (u+7) 5 1 && latch f t (u+5) 114 32.
Lemma checked : (let f:=cache in forallb (fun b => forallb (inspect f b) (seq 0 16)) (seq 0 8)) = true.
Proof. vm_compute;reflexivity. Qed.
End SqNextAlloc.
