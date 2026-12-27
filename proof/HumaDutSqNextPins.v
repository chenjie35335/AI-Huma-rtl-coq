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
Import StqUpdate StqWrite StqTrace.
Module SqNextPins.
(* Route the packed eight-bit STQ control update back to each entry.
   The table lists candidate cell locations. The equality checks below
   verify every row including all three output-flop slices. *)
Record wires := Port {
  bundle : pin; b7 : pin; b6 : pin; b5 : pin; b4 : pin; b3 : pin;
  set_sc : pin; set_pass : pin; set_sup : pin; lose : pin; sup1 : pin;
  mark : pin; cm_go : pin; reject : pin; fail : pin; nope : pin; pass5 : pin }.
Definition ports := [
  Port (Pin 279154 810 48) (Pin 117901 313 57) (Pin 279197 809 539) (Pin 117893 313 838) (Pin 279190 809 540)
    (Pin 279194 809 537) (Pin 117904 324 139) (Pin 117846 431 237) (Pin 117848 431 238) (Pin 117847 95 335)
    (Pin 117795 391 378) (Pin 117799 388 258) (Pin 114755 386 214) (Pin 117798 288 76) (Pin 117797 43 2)
    (Pin 117796 11 237) (Pin 117845 51 1);
  Port (Pin 279071 810 45) (Pin 118080 313 62) (Pin 279090 809 534) (Pin 118073 313 840) (Pin 279082 809 535)
    (Pin 279086 809 532) (Pin 118083 324 143) (Pin 118027 431 239) (Pin 118029 431 240) (Pin 118028 95 336)
    (Pin 117974 391 380) (Pin 117978 388 260) (Pin 114775 386 215) (Pin 117977 288 77) (Pin 117976 43 8)
    (Pin 117975 11 260) (Pin 118026 51 2);
  Port (Pin 278844 810 42) (Pin 118259 313 66) (Pin 278892 809 529) (Pin 118251 313 842) (Pin 278884 809 530)
    (Pin 278888 809 527) (Pin 118262 324 147) (Pin 118204 431 241) (Pin 118206 431 242) (Pin 118205 95 337)
    (Pin 118152 391 382) (Pin 118157 388 262) (Pin 114795 386 216) (Pin 118156 288 78) (Pin 118155 43 14)
    (Pin 118153 11 283) (Pin 118203 51 3);
  Port (Pin 278772 810 39) (Pin 118437 313 70) (Pin 278798 809 524) (Pin 118429 313 844) (Pin 278790 809 525)
    (Pin 278795 809 522) (Pin 118440 324 151) (Pin 118382 431 243) (Pin 118384 431 244) (Pin 118383 95 338)
    (Pin 118329 391 384) (Pin 118333 388 264) (Pin 114814 386 217) (Pin 118332 288 79) (Pin 118331 43 20)
    (Pin 118330 11 306) (Pin 118381 51 4);
  Port (Pin 278703 810 36) (Pin 118612 313 74) (Pin 278726 809 519) (Pin 118605 313 846) (Pin 278718 809 520)
    (Pin 278722 809 517) (Pin 118615 324 155) (Pin 118563 431 245) (Pin 118565 431 246) (Pin 118564 95 339)
    (Pin 118509 391 386) (Pin 118514 388 266) (Pin 114834 386 218) (Pin 118513 288 80) (Pin 118512 43 26)
    (Pin 118510 11 329) (Pin 118562 51 5);
  Port (Pin 278590 810 33) (Pin 118794 313 78) (Pin 278648 809 514) (Pin 118786 313 848) (Pin 278641 809 515)
    (Pin 278645 809 512) (Pin 118797 324 159) (Pin 118739 431 247) (Pin 118741 431 248) (Pin 118740 95 340)
    (Pin 118687 391 388) (Pin 118691 388 268) (Pin 114853 386 219) (Pin 118690 288 81) (Pin 118689 43 32)
    (Pin 118688 11 352) (Pin 118738 51 6);
  Port (Pin 277783 810 30) (Pin 118974 313 82) (Pin 278516 809 509) (Pin 118966 313 850) (Pin 278507 809 510)
    (Pin 278513 809 507) (Pin 118977 324 163) (Pin 118919 431 249) (Pin 118921 431 250) (Pin 118920 95 341)
    (Pin 118865 391 390) (Pin 118870 388 270) (Pin 114871 386 220) (Pin 118869 288 82) (Pin 118868 43 38)
    (Pin 118866 11 375) (Pin 118918 51 7);
  Port (Pin 277701 810 27) (Pin 119150 313 86) (Pin 277727 809 504) (Pin 119142 314 1) (Pin 277719 809 505)
    (Pin 277724 809 502) (Pin 119153 324 167) (Pin 119097 431 251) (Pin 119099 431 252) (Pin 119098 95 342)
    (Pin 119047 391 392) (Pin 119051 388 272) (Pin 114891 386 221) (Pin 119050 288 83) (Pin 119049 43 44)
    (Pin 119048 11 398) (Pin 119096 51 8);
  Port (Pin 277618 810 24) (Pin 119332 313 90) (Pin 277646 809 499) (Pin 119324 314 3) (Pin 277638 809 500)
    (Pin 277643 809 497) (Pin 119335 324 171) (Pin 119276 431 253) (Pin 119278 431 254) (Pin 119277 95 343)
    (Pin 119223 391 394) (Pin 119227 388 274) (Pin 114910 386 222) (Pin 119226 288 84) (Pin 119225 43 50)
    (Pin 119224 11 421) (Pin 119275 51 9);
  Port (Pin 277538 810 21) (Pin 119509 313 94) (Pin 277564 809 494) (Pin 119501 314 5) (Pin 277556 809 495)
    (Pin 277560 809 492) (Pin 119512 324 175) (Pin 119456 431 255) (Pin 119458 431 256) (Pin 119457 95 344)
    (Pin 119403 391 396) (Pin 119407 388 276) (Pin 114930 386 223) (Pin 119406 288 85) (Pin 119405 43 56)
    (Pin 119404 11 444) (Pin 119455 51 10);
  Port (Pin 277438 810 18) (Pin 119688 313 98) (Pin 277484 809 489) (Pin 119680 314 7) (Pin 277477 809 490)
    (Pin 277481 809 487) (Pin 119691 324 179) (Pin 119633 431 257) (Pin 119635 431 258) (Pin 119634 95 345)
    (Pin 119583 391 398) (Pin 119587 388 278) (Pin 114949 386 224) (Pin 119586 288 86) (Pin 119585 43 62)
    (Pin 119584 11 467) (Pin 119632 51 11);
  Port (Pin 277352 810 15) (Pin 119868 313 102) (Pin 277382 809 484) (Pin 119861 314 9) (Pin 277373 809 485)
    (Pin 277378 809 482) (Pin 119871 324 183) (Pin 119814 431 259) (Pin 119816 431 260) (Pin 119815 95 346)
    (Pin 119760 391 400) (Pin 119764 388 280) (Pin 114969 386 225) (Pin 119763 288 87) (Pin 119762 43 68)
    (Pin 119761 11 490) (Pin 119813 51 12);
  Port (Pin 277263 810 12) (Pin 120046 313 106) (Pin 277298 809 479) (Pin 120038 314 11) (Pin 277289 809 480)
    (Pin 277294 809 477) (Pin 120049 324 187) (Pin 119994 431 261) (Pin 119996 431 262) (Pin 119995 95 347)
    (Pin 119939 391 402) (Pin 119944 388 282) (Pin 114987 386 226) (Pin 119943 288 88) (Pin 119942 43 74)
    (Pin 119940 11 513) (Pin 119993 51 13);
  Port (Pin 277181 810 9) (Pin 120225 313 110) (Pin 277210 809 474) (Pin 120217 314 13) (Pin 277203 809 475)
    (Pin 277207 809 472) (Pin 120228 324 191) (Pin 120170 431 263) (Pin 120172 431 264) (Pin 120171 95 348)
    (Pin 120119 391 404) (Pin 120123 388 284) (Pin 115004 386 227) (Pin 120122 288 89) (Pin 120121 43 80)
    (Pin 120120 11 536) (Pin 120169 51 14);
  Port (Pin 277103 810 6) (Pin 120404 313 114) (Pin 277128 809 469) (Pin 120396 314 15) (Pin 277121 809 470)
    (Pin 277125 809 467) (Pin 120407 324 195) (Pin 120352 431 265) (Pin 120354 431 266) (Pin 120353 95 349)
    (Pin 120298 391 406) (Pin 120303 388 286) (Pin 115022 386 228) (Pin 120302 288 90) (Pin 120301 43 86)
    (Pin 120299 11 559) (Pin 120351 51 15);
  Port (Pin 277030 810 3) (Pin 120582 313 118) (Pin 277052 809 464) (Pin 120574 314 17) (Pin 277045 809 465)
    (Pin 277049 809 462) (Pin 120585 324 199) (Pin 120528 431 267) (Pin 120530 431 268) (Pin 120529 95 350)
    (Pin 120477 391 408) (Pin 120481 388 288) (Pin 115041 386 229) (Pin 120480 288 91) (Pin 120479 43 92)
    (Pin 120478 11 582) (Pin 120527 51 16);
  Port (Pin 276923 810 0) (Pin 120760 313 122) (Pin 276986 809 459) (Pin 120752 314 19) (Pin 276979 809 460)
    (Pin 276983 809 457) (Pin 120763 324 203) (Pin 120705 431 269) (Pin 120707 431 270) (Pin 120706 95 351)
    (Pin 120651 391 410) (Pin 120656 388 290) (Pin 115061 386 230) (Pin 120655 288 92) (Pin 120654 43 98)
    (Pin 120652 11 605) (Pin 120704 51 17);
  Port (Pin 276852 809 717) (Pin 120937 313 126) (Pin 276875 809 454) (Pin 120928 314 21) (Pin 276868 809 455)
    (Pin 276872 809 452) (Pin 120940 324 207) (Pin 120886 431 271) (Pin 120888 431 272) (Pin 120887 95 352)
    (Pin 120833 391 412) (Pin 120837 388 292) (Pin 115081 386 231) (Pin 120836 288 93) (Pin 120835 43 104)
    (Pin 120834 11 628) (Pin 120885 51 18);
  Port (Pin 276772 809 714) (Pin 121118 313 130) (Pin 276798 809 449) (Pin 121110 314 23) (Pin 276791 809 450)
    (Pin 276795 809 447) (Pin 121121 324 211) (Pin 121063 431 273) (Pin 121065 431 274) (Pin 121064 95 353)
    (Pin 121011 391 414) (Pin 121015 388 294) (Pin 115100 386 232) (Pin 121014 288 94) (Pin 121013 43 110)
    (Pin 121012 11 651) (Pin 121062 51 19);
  Port (Pin 276696 809 711) (Pin 121296 313 134) (Pin 276717 809 444) (Pin 121289 314 25) (Pin 276710 809 445)
    (Pin 276714 809 442) (Pin 121299 324 215) (Pin 121242 431 275) (Pin 121244 431 276) (Pin 121243 95 354)
    (Pin 121189 391 416) (Pin 121193 388 296) (Pin 115120 386 233) (Pin 121192 288 95) (Pin 121191 43 116)
    (Pin 121190 11 674) (Pin 121241 51 20);
  Port (Pin 276606 809 708) (Pin 121474 313 138) (Pin 276637 809 439) (Pin 121466 314 27) (Pin 276630 809 440)
    (Pin 276634 809 437) (Pin 121477 324 219) (Pin 121420 431 277) (Pin 121422 431 278) (Pin 121421 95 355)
    (Pin 121370 391 418) (Pin 121375 388 298) (Pin 115139 386 234) (Pin 121374 288 96) (Pin 121373 43 122)
    (Pin 121371 11 697) (Pin 121419 51 21);
  Port (Pin 276415 809 705) (Pin 121655 313 142) (Pin 276485 809 434) (Pin 121647 314 29) (Pin 276478 809 435)
    (Pin 276482 809 432) (Pin 121658 324 223) (Pin 121599 431 279) (Pin 121601 431 280) (Pin 121600 95 356)
    (Pin 121546 391 420) (Pin 121550 388 300) (Pin 115158 386 235) (Pin 121549 288 97) (Pin 121548 43 128)
    (Pin 121547 11 720) (Pin 121598 51 22);
  Port (Pin 276245 809 702) (Pin 121831 313 146) (Pin 276300 809 429) (Pin 121823 314 31) (Pin 276293 809 430)
    (Pin 276297 809 427) (Pin 121834 324 227) (Pin 121779 431 281) (Pin 121781 431 282) (Pin 121780 95 357)
    (Pin 121725 391 422) (Pin 121730 388 302) (Pin 115177 386 236) (Pin 121729 288 98) (Pin 121728 43 134)
    (Pin 121726 11 743) (Pin 121778 51 23);
  Port (Pin 276109 809 699) (Pin 122010 313 150) (Pin 276131 809 424) (Pin 122002 314 33) (Pin 276124 809 425)
    (Pin 276128 809 422) (Pin 122013 324 231) (Pin 121955 431 283) (Pin 121957 431 284) (Pin 121956 95 358)
    (Pin 121904 391 424) (Pin 121908 388 304) (Pin 115196 386 237) (Pin 121907 288 99) (Pin 121906 43 140)
    (Pin 121905 11 766) (Pin 121954 51 24);
  Port (Pin 276041 809 696) (Pin 122190 313 154) (Pin 276063 809 419) (Pin 122182 314 35) (Pin 276056 809 420)
    (Pin 276060 809 417) (Pin 122193 324 235) (Pin 122137 431 285) (Pin 122139 431 286) (Pin 122138 95 359)
    (Pin 122082 391 426) (Pin 122087 388 306) (Pin 115217 386 238) (Pin 122086 288 100) (Pin 122085 43 146)
    (Pin 122083 11 789) (Pin 122136 51 25);
  Port (Pin 275973 809 693) (Pin 122367 313 158) (Pin 275995 809 414) (Pin 122359 314 37) (Pin 275988 809 415)
    (Pin 275992 809 412) (Pin 122370 324 239) (Pin 122314 431 287) (Pin 122316 431 288) (Pin 122315 95 360)
    (Pin 122262 391 428) (Pin 122266 388 308) (Pin 115236 386 239) (Pin 122265 288 101) (Pin 122264 43 152)
    (Pin 122263 11 812) (Pin 122313 51 26);
  Port (Pin 275906 809 690) (Pin 122547 313 162) (Pin 275928 809 409) (Pin 122539 314 39) (Pin 275921 809 410)
    (Pin 275925 809 407) (Pin 122550 324 243) (Pin 122492 431 289) (Pin 122494 431 290) (Pin 122493 95 361)
    (Pin 122439 391 430) (Pin 122443 388 310) (Pin 115256 386 240) (Pin 122442 288 102) (Pin 122441 43 158)
    (Pin 122440 11 835) (Pin 122491 51 27);
  Port (Pin 275834 809 687) (Pin 122722 313 166) (Pin 275856 809 404) (Pin 122715 314 41) (Pin 275849 809 405)
    (Pin 275853 809 402) (Pin 122725 324 247) (Pin 122672 431 291) (Pin 122674 431 292) (Pin 122673 95 362)
    (Pin 122619 391 432) (Pin 122623 388 312) (Pin 115276 386 241) (Pin 122622 288 103) (Pin 122621 43 164)
    (Pin 122620 11 858) (Pin 122671 51 28);
  Port (Pin 275761 809 684) (Pin 122903 313 170) (Pin 275784 809 399) (Pin 122895 314 43) (Pin 275776 809 400)
    (Pin 275781 809 397) (Pin 122906 324 251) (Pin 122847 431 293) (Pin 122849 431 294) (Pin 122848 95 363)
    (Pin 122796 391 434) (Pin 122801 388 314) (Pin 115294 386 242) (Pin 122800 288 104) (Pin 122799 43 170)
    (Pin 122797 11 881) (Pin 122846 51 29);
  Port (Pin 275687 809 681) (Pin 123082 313 174) (Pin 275712 809 394) (Pin 123074 314 45) (Pin 275704 809 395)
    (Pin 275709 809 392) (Pin 123085 324 255) (Pin 123027 431 295) (Pin 123029 431 296) (Pin 123028 95 364)
    (Pin 122974 391 436) (Pin 122978 388 316) (Pin 115312 386 243) (Pin 122977 288 105) (Pin 122976 43 176)
    (Pin 122975 11 904) (Pin 123026 51 30);
  Port (Pin 275613 809 678) (Pin 123259 313 178) (Pin 275635 809 389) (Pin 123251 314 47) (Pin 275628 809 390)
    (Pin 275632 809 387) (Pin 123262 324 259) (Pin 123206 431 297) (Pin 123208 431 298) (Pin 123207 95 365)
    (Pin 123154 391 438) (Pin 123159 388 318) (Pin 115329 386 244) (Pin 123158 288 106) (Pin 123157 43 182)
    (Pin 123155 11 927) (Pin 123205 51 31);
  Port (Pin 275538 809 675) (Pin 123439 313 182) (Pin 275563 809 384) (Pin 123431 314 49) (Pin 275555 809 385)
    (Pin 275560 809 382) (Pin 123442 324 263) (Pin 123384 431 299) (Pin 123386 431 300) (Pin 123385 95 366)
    (Pin 123332 391 440) (Pin 123336 388 320) (Pin 115349 386 245) (Pin 123335 288 107) (Pin 123334 43 188)
    (Pin 123333 11 950) (Pin 123383 51 32);
  Port (Pin 275462 809 672) (Pin 123617 313 186) (Pin 275485 809 379) (Pin 123609 314 51) (Pin 275477 809 380)
    (Pin 275481 809 377) (Pin 123620 324 267) (Pin 123564 431 301) (Pin 123566 431 302) (Pin 123565 95 367)
    (Pin 123510 391 442) (Pin 123515 388 322) (Pin 115369 386 246) (Pin 123514 288 108) (Pin 123513 43 194)
    (Pin 123511 11 973) (Pin 123563 51 33);
  Port (Pin 275388 809 669) (Pin 123795 313 190) (Pin 275414 809 374) (Pin 123787 314 53) (Pin 275406 809 375)
    (Pin 275410 809 372) (Pin 123798 324 271) (Pin 123740 431 303) (Pin 123742 431 304) (Pin 123741 95 368)
    (Pin 123691 391 444) (Pin 123695 388 324) (Pin 115388 386 247) (Pin 123694 288 109) (Pin 123693 43 200)
    (Pin 123692 11 996) (Pin 123739 51 34);
  Port (Pin 275311 809 666) (Pin 123976 313 194) (Pin 275337 809 369) (Pin 123969 314 55) (Pin 275329 809 370)
    (Pin 275333 809 367) (Pin 123979 324 275) (Pin 123921 431 305) (Pin 123923 431 306) (Pin 123922 95 369)
    (Pin 123867 391 446) (Pin 123872 388 326) (Pin 115408 386 248) (Pin 123871 288 110) (Pin 123870 43 206)
    (Pin 123868 11 1019) (Pin 123920 51 35);
  Port (Pin 275242 809 663) (Pin 124152 313 198) (Pin 275264 809 364) (Pin 124144 314 57) (Pin 275257 809 365)
    (Pin 275261 809 362) (Pin 124155 324 279) (Pin 124100 431 307) (Pin 124102 431 308) (Pin 124101 95 370)
    (Pin 124047 391 448) (Pin 124051 388 328) (Pin 115427 386 249) (Pin 124050 288 111) (Pin 124049 43 212)
    (Pin 124048 11 1042) (Pin 124099 51 36);
  Port (Pin 275165 809 660) (Pin 124332 313 202) (Pin 275191 809 359) (Pin 124324 314 59) (Pin 275182 809 360)
    (Pin 275187 809 357) (Pin 124335 324 283) (Pin 124277 431 309) (Pin 124279 431 310) (Pin 124278 95 371)
    (Pin 124224 391 450) (Pin 124230 388 330) (Pin 115447 386 250) (Pin 124229 288 112) (Pin 124228 43 218)
    (Pin 124225 11 1065) (Pin 124276 51 37);
  Port (Pin 275088 809 657) (Pin 124510 313 206) (Pin 275114 809 354) (Pin 124502 314 61) (Pin 275105 809 355)
    (Pin 275110 809 352) (Pin 124513 324 287) (Pin 124458 431 311) (Pin 124460 431 312) (Pin 124459 95 372)
    (Pin 124404 391 452) (Pin 124408 388 332) (Pin 115465 386 251) (Pin 124407 288 113) (Pin 124406 43 224)
    (Pin 124405 11 1088) (Pin 124457 51 38);
  Port (Pin 275017 809 654) (Pin 124689 313 210) (Pin 275041 809 349) (Pin 124681 314 63) (Pin 275034 809 350)
    (Pin 275038 809 347) (Pin 124692 324 291) (Pin 124635 431 313) (Pin 124637 431 314) (Pin 124636 95 373)
    (Pin 124583 391 454) (Pin 124588 388 334) (Pin 115483 386 252) (Pin 124587 288 114) (Pin 124586 43 230)
    (Pin 124584 11 1111) (Pin 124634 51 39);
  Port (Pin 274941 809 651) (Pin 124866 313 214) (Pin 274965 809 344) (Pin 124858 314 65) (Pin 274958 809 345)
    (Pin 274962 809 342) (Pin 124869 324 295) (Pin 124811 431 315) (Pin 124813 431 316) (Pin 124812 95 374)
    (Pin 124758 391 456) (Pin 124762 388 336) (Pin 115503 386 253) (Pin 124761 288 115) (Pin 124760 43 236)
    (Pin 124759 11 1134) (Pin 124810 51 40);
  Port (Pin 274867 809 648) (Pin 125043 313 218) (Pin 274892 809 339) (Pin 125035 314 67) (Pin 274885 809 340)
    (Pin 274889 809 337) (Pin 125046 324 299) (Pin 124992 431 317) (Pin 124994 431 318) (Pin 124993 95 375)
    (Pin 124939 391 458) (Pin 124944 388 338) (Pin 115523 386 254) (Pin 124943 288 116) (Pin 124942 43 242)
    (Pin 124940 11 1157) (Pin 124991 51 41);
  Port (Pin 274792 809 645) (Pin 125222 313 222) (Pin 274817 809 334) (Pin 125214 314 69) (Pin 274810 809 335)
    (Pin 274814 809 332) (Pin 125225 324 303) (Pin 125167 431 319) (Pin 125169 431 320) (Pin 125168 95 376)
    (Pin 125114 391 460) (Pin 125118 388 340) (Pin 115543 386 255) (Pin 125117 288 117) (Pin 125116 43 248)
    (Pin 125115 11 1180) (Pin 125166 51 42);
  Port (Pin 274717 809 642) (Pin 125408 313 226) (Pin 274743 809 329) (Pin 125400 314 71) (Pin 274735 809 330)
    (Pin 274739 809 327) (Pin 125411 324 307) (Pin 125353 431 321) (Pin 125355 431 322) (Pin 125354 95 377)
    (Pin 125299 391 462) (Pin 125304 388 342) (Pin 115563 386 256) (Pin 125303 288 118) (Pin 125302 43 254)
    (Pin 125300 11 1203) (Pin 125352 51 43);
  Port (Pin 274646 809 639) (Pin 125589 313 230) (Pin 274668 809 324) (Pin 125581 314 73) (Pin 274661 809 325)
    (Pin 274665 809 322) (Pin 125592 324 311) (Pin 125535 431 323) (Pin 125537 431 324) (Pin 125536 95 378)
    (Pin 125481 391 464) (Pin 125485 388 344) (Pin 115582 386 257) (Pin 125484 288 119) (Pin 125483 43 260)
    (Pin 125482 11 1226) (Pin 125534 51 44);
  Port (Pin 274573 809 636) (Pin 125764 313 234) (Pin 274596 809 319) (Pin 125755 314 75) (Pin 274589 809 320)
    (Pin 274593 809 317) (Pin 125767 324 315) (Pin 125712 431 325) (Pin 125714 431 326) (Pin 125713 95 379)
    (Pin 125662 391 466) (Pin 125666 388 346) (Pin 115601 386 258) (Pin 125665 288 120) (Pin 125664 43 266)
    (Pin 125663 11 1249) (Pin 125711 51 45);
  Port (Pin 274499 809 633) (Pin 125945 313 238) (Pin 274523 809 314) (Pin 125937 314 77) (Pin 274515 809 315)
    (Pin 274519 809 312) (Pin 125948 324 319) (Pin 125890 431 327) (Pin 125892 431 328) (Pin 125891 95 380)
    (Pin 125838 391 468) (Pin 125842 388 348) (Pin 115619 386 259) (Pin 125841 288 121) (Pin 125840 43 272)
    (Pin 125839 11 1272) (Pin 125889 51 46);
  Port (Pin 274426 809 630) (Pin 126122 313 242) (Pin 274450 809 309) (Pin 126114 314 79) (Pin 274442 809 310)
    (Pin 274447 809 307) (Pin 126125 324 323) (Pin 126067 431 329) (Pin 126069 431 330) (Pin 126068 95 381)
    (Pin 126012 391 470) (Pin 126017 388 350) (Pin 115637 386 260) (Pin 126016 288 122) (Pin 126015 43 278)
    (Pin 126013 12 1) (Pin 126066 51 47);
  Port (Pin 274354 809 627) (Pin 126298 313 246) (Pin 274379 809 304) (Pin 126290 314 81) (Pin 274371 809 305)
    (Pin 274375 809 302) (Pin 126301 324 327) (Pin 126247 431 331) (Pin 126249 431 332) (Pin 126248 95 382)
    (Pin 126194 391 472) (Pin 126198 388 352) (Pin 115657 386 261) (Pin 126197 288 123) (Pin 126196 43 284)
    (Pin 126195 12 24) (Pin 126246 51 48);
  Port (Pin 274281 809 624) (Pin 126476 313 250) (Pin 274305 809 299) (Pin 126468 314 83) (Pin 274297 809 300)
    (Pin 274302 809 297) (Pin 126479 324 331) (Pin 126423 431 333) (Pin 126425 431 334) (Pin 126424 95 383)
    (Pin 126370 391 474) (Pin 126375 388 354) (Pin 115676 386 262) (Pin 126374 288 124) (Pin 126373 43 290)
    (Pin 126371 12 47) (Pin 126422 51 49);
  Port (Pin 274207 809 621) (Pin 126652 313 254) (Pin 274231 809 294) (Pin 126644 314 85) (Pin 274223 809 295)
    (Pin 274228 809 292) (Pin 126655 324 335) (Pin 126598 431 335) (Pin 126600 431 336) (Pin 126599 95 384)
    (Pin 126548 391 476) (Pin 126552 388 356) (Pin 115696 386 263) (Pin 126551 288 125) (Pin 126550 43 296)
    (Pin 126549 12 70) (Pin 126597 51 50);
  Port (Pin 274133 809 618) (Pin 126832 313 258) (Pin 274157 809 289) (Pin 126825 314 87) (Pin 274149 809 290)
    (Pin 274154 809 287) (Pin 126835 324 339) (Pin 126778 431 337) (Pin 126780 431 338) (Pin 126779 95 385)
    (Pin 126724 391 478) (Pin 126729 388 358) (Pin 115715 386 264) (Pin 126728 288 126) (Pin 126727 43 302)
    (Pin 126725 12 93) (Pin 126777 51 51);
  Port (Pin 274058 809 615) (Pin 127006 313 262) (Pin 274082 809 284) (Pin 126999 314 89) (Pin 274074 809 285)
    (Pin 274079 809 282) (Pin 127009 324 343) (Pin 126952 431 339) (Pin 126954 431 340) (Pin 126953 95 386)
    (Pin 126899 391 480) (Pin 126903 388 360) (Pin 115735 386 265) (Pin 126902 288 127) (Pin 126901 43 308)
    (Pin 126900 12 116) (Pin 126951 51 52);
  Port (Pin 273978 809 612) (Pin 127182 313 266) (Pin 274009 809 279) (Pin 127175 314 91) (Pin 274001 809 280)
    (Pin 274005 809 277) (Pin 127185 324 347) (Pin 127131 431 341) (Pin 127133 431 342) (Pin 127132 95 387)
    (Pin 127081 391 482) (Pin 127086 388 362) (Pin 115754 386 266) (Pin 127085 288 128) (Pin 127084 43 314)
    (Pin 127082 12 139) (Pin 127130 51 53);
  Port (Pin 273901 809 609) (Pin 127363 313 270) (Pin 273927 809 274) (Pin 127355 314 93) (Pin 273919 809 275)
    (Pin 273924 809 272) (Pin 127366 324 351) (Pin 127307 431 343) (Pin 127309 431 344) (Pin 127308 95 388)
    (Pin 127257 391 484) (Pin 127261 388 364) (Pin 115772 386 267) (Pin 127260 288 129) (Pin 127259 43 320)
    (Pin 127258 12 162) (Pin 127306 51 54);
  Port (Pin 273826 809 606) (Pin 127539 313 274) (Pin 273851 809 269) (Pin 127531 314 95) (Pin 273844 809 270)
    (Pin 273848 809 267) (Pin 127542 324 355) (Pin 127484 431 345) (Pin 127486 431 346) (Pin 127485 95 389)
    (Pin 127432 391 486) (Pin 127436 388 366) (Pin 115791 386 268) (Pin 127435 288 130) (Pin 127434 43 326)
    (Pin 127433 12 185) (Pin 127483 51 55);
  Port (Pin 273748 809 603) (Pin 127716 313 278) (Pin 273775 809 264) (Pin 127709 314 97) (Pin 273767 809 265)
    (Pin 273772 809 262) (Pin 127719 324 359) (Pin 127666 431 347) (Pin 127668 431 348) (Pin 127667 95 390)
    (Pin 127613 391 488) (Pin 127617 388 368) (Pin 115811 386 269) (Pin 127616 288 131) (Pin 127615 44 2)
    (Pin 127614 12 208) (Pin 127665 51 56);
  Port (Pin 273672 809 600) (Pin 127877 313 282) (Pin 273698 809 259) (Pin 127870 314 99) (Pin 273689 809 260)
    (Pin 273694 809 257) (Pin 127880 324 363) (Pin 127828 431 349) (Pin 127830 431 350) (Pin 127829 95 391)
    (Pin 127779 391 490) (Pin 127784 388 370) (Pin 115831 386 270) (Pin 127783 288 132) (Pin 127782 44 8)
    (Pin 127780 12 231) (Pin 127827 51 57);
  Port (Pin 273582 809 597) (Pin 128033 313 286) (Pin 273623 809 254) (Pin 128025 314 101) (Pin 273616 809 255)
    (Pin 273620 809 252) (Pin 128036 324 367) (Pin 127984 431 351) (Pin 127986 431 352) (Pin 127985 95 392)
    (Pin 127936 391 492) (Pin 127940 388 372) (Pin 115851 386 271) (Pin 127939 288 133) (Pin 127938 44 14)
    (Pin 127937 12 254) (Pin 127983 51 58);
  Port (Pin 273503 809 594) (Pin 128189 313 290) (Pin 273532 809 249) (Pin 128182 314 103) (Pin 273524 809 250)
    (Pin 273528 809 247) (Pin 128192 324 371) (Pin 128141 431 353) (Pin 128143 431 354) (Pin 128142 95 393)
    (Pin 128093 391 494) (Pin 128097 388 374) (Pin 115870 386 272) (Pin 128096 288 134) (Pin 128095 44 20)
    (Pin 128094 12 277) (Pin 128140 51 59);
  Port (Pin 360228 809 591) (Pin 128346 313 294) (Pin 273449 809 244) (Pin 128339 314 105) (Pin 273441 809 245)
    (Pin 273446 809 242) (Pin 128349 324 375) (Pin 128298 431 355) (Pin 128300 431 356) (Pin 128299 95 394)
    (Pin 128249 391 496) (Pin 128253 388 376) (Pin 115890 386 273) (Pin 128252 288 135) (Pin 128251 44 26)
    (Pin 128250 12 300) (Pin 128297 51 60);
  Port (Pin 360156 810 63) (Pin 128502 313 298) (Pin 360180 809 559) (Pin 128495 314 107) (Pin 360172 809 560)
    (Pin 360177 809 557) (Pin 128505 324 379) (Pin 128453 431 357) (Pin 128455 431 358) (Pin 128454 95 395)
    (Pin 128405 391 498) (Pin 128409 388 378) (Pin 115907 386 274) (Pin 128408 288 136) (Pin 128407 44 32)
    (Pin 128406 12 323) (Pin 128452 51 61);
  Port (Pin 360083 810 57) (Pin 128664 313 302) (Pin 360108 809 554) (Pin 128657 314 109) (Pin 360100 809 555)
    (Pin 360104 809 552) (Pin 128667 324 383) (Pin 128616 431 359) (Pin 128618 431 360) (Pin 128617 95 396)
    (Pin 128566 391 500) (Pin 128570 388 380) (Pin 115925 386 275) (Pin 128569 288 137) (Pin 128568 44 38)
    (Pin 128567 12 346) (Pin 128615 51 62);
  Port (Pin 360009 810 54) (Pin 128831 313 306) (Pin 360033 809 549) (Pin 128824 314 111) (Pin 360026 809 550)
    (Pin 360030 809 547) (Pin 128834 324 387) (Pin 128779 431 361) (Pin 128781 431 362) (Pin 128780 95 397)
    (Pin 128727 391 502) (Pin 128731 388 382) (Pin 115944 386 276) (Pin 128730 288 138) (Pin 128729 44 44)
    (Pin 128728 12 369) (Pin 128778 51 63);
  Port (Pin 359920 810 51) (Pin 129008 313 310) (Pin 359950 809 544) (Pin 129000 314 113) (Pin 359942 809 545)
    (Pin 359947 809 542) (Pin 129011 324 391) (Pin 128954 431 363) (Pin 128956 431 364) (Pin 128955 95 398)
    (Pin 128902 391 504) (Pin 128906 388 384) (Pin 115963 386 277) (Pin 128905 288 139) (Pin 128904 44 50)
    (Pin 128903 12 392) (Pin 128953 51 64)].
Definition route q := nth (Z.to_nat q) ports (hd
  (let z := Pin 0 0 0 in Port z z z z z z z z z z z z z z z z z) ports).
Definition cache :=
  let b11 := bank 11 in
  let b12 := bank 12 in
  let b43 := bank 43 in
  let b44 := bank 44 in
  let b51 := bank 51 in
  let b95 := bank 95 in
  let b288 := bank 288 in
  let b313 := bank 313 in
  let b314 := bank 314 in
  let b324 := bank 324 in
  let b386 := bank 386 in
  let b388 := bank 388 in
  let b391 := bank 391 in
  let b431 := bank 431 in
  let b809 := bank 809 in
  let b810 := bank 810 in
  let b856 := bank 856 in
  let b857 := bank 857 in
  fun p n => nth_error (
    if Z.of_nat p =? 11 then b11 else
    if Z.of_nat p =? 12 then b12 else
    if Z.of_nat p =? 43 then b43 else
    if Z.of_nat p =? 44 then b44 else
    if Z.of_nat p =? 51 then b51 else
    if Z.of_nat p =? 95 then b95 else
    if Z.of_nat p =? 288 then b288 else
    if Z.of_nat p =? 313 then b313 else
    if Z.of_nat p =? 314 then b314 else
    if Z.of_nat p =? 324 then b324 else
    if Z.of_nat p =? 386 then b386 else
    if Z.of_nat p =? 388 then b388 else
    if Z.of_nat p =? 391 then b391 else
    if Z.of_nat p =? 431 then b431 else
    if Z.of_nat p =? 809 then b809 else
    if Z.of_nat p =? 810 then b810 else
    if Z.of_nat p =? 856 then b856 else
    if Z.of_nat p =? 857 then b857 else
    bank p) n.
Lemma cached p n : cache p n = row_at cells p n.
Proof.
  unfold cache. enough (forall p, nth_error (bank p) n = row_at cells p n) as T.
  { repeat match goal with
    | |- context[if Z.of_nat p =? ?k then _ else _] =>
      destruct (Z.of_nat p =? k) eqn:?; [replace p with (Z.to_nat k) by
        (match goal with E : (Z.of_nat p =? k) = true |- _ => apply Z.eqb_eq in E;lia end);apply T|]
    end. apply T. }
  clear p. intro p. unfold bank,row_at. destruct (nth_error cells p) as [s|];[destruct (RV.decode s)|];
    try reflexivity;destruct n;reflexivity.
Qed.
Definition go := Pin 282476 427 697.
Definition action q := slice go 64 q 1.
Definition stack t := Select.tree 1 (ref (b7 t)) (ref (b6 t)) (ref (b5 t)) (ref (b4 t))
  (ref (b3 t)) (ref (set_sc t)) (ref (set_pass t)) (ref (set_sup t)).
Definition latch f q d o :=
  let a := old q d in
  id a = base q + d /\ member f a 1 /\ f (pg a) (ix a) =
  Some (RV.Eqn (id a) 1 true None (RV.resize 1 (slice (bundle (route q)) 8 o 1))).
Definition verified f q :=
  let t := route q in let u := port_at q in
  member f (b7 t) 1 /\ member f (b6 t) 1 /\ member f (b5 t) 1 /\
  member f (b4 t) 1 /\ member f (b3 t) 1 /\ member f (cm_go t) 1 /\
  member f (pass5 t) 1 /\ member f (bundle t) 8 /\
  route_eq f (nope t) 1 (VExprUniOp VUniNot (ref (old q 18))) /\
  route_eq f (fail t) 1 (VExprBinOp VBinLAnd (ref (old q 8)) (ref (nope t))) /\
  route_eq f (reject t) 1 (VExprBinOp VBinLOr (node 89879) (ref (fail t))) /\
  route_eq f (mark t) 1 (VExprBinOp VBinLAnd (ref (cm_go t)) (ref (reject t))) /\
  route_eq f (sup1 t) 1 (VExprBinOp VBinBOr (ref (old q 19)) (ref (mark t))) /\
  route_eq f (lose t) 1 (VExprUniOp VUniNot (ref (pass5 t))) /\
  route_eq f (set_sc t) 1 (VExprCond (ref (sta u)) (slice (sta_payload u) 58 0 1) (ref (old q 8))) /\
  route_eq f (set_pass t) 1 (VExprCond (action q) (ref (pass5 t)) (ref (old q 18))) /\
  route_eq f (set_sup t) 1 (VExprCond (action q) (ref (lose t)) (ref (sup1 t))) /\
  route_eq f (bundle t) 8 (VExprCond (ref (alloc u)) (RV.lit 8 0) (stack t)) /\
  latch f q 8 2 /\ latch f q 18 1 /\ latch f q 19 0.
Definition tested ns := fold_right (fun n P => verified cache (Z.of_nat n) /\ P) True ns.
Lemma all_checked : tested (seq 0 64).
Proof. vm_compute. do 64 (split;[repeat constructor|]). exact I. Qed.
Lemma compatible (f g:nat -> nat -> option RV.equation) q :
  (forall p n, f p n = g p n) -> verified f q -> verified g q.
Proof.
  intros E C. unfold verified,latch,member,route_eq in C |- *.
  repeat rewrite E in C. exact C.
Qed.
Lemma valid q : 0 <= q < 64 -> verified (row_at cells) q.
Proof.
  intro Q.
  assert (C : verified cache q).
  { assert (N : In (Z.to_nat q) (seq 0 64)) by (apply in_seq;lia).
    pose proof all_checked as K. revert N K. generalize (seq 0 64).
    induction l as [|n ns IH];[contradiction|]. intros [E|N] [P R].
    - rewrite E,Z2Nat.id in P by lia. exact P.
    - now apply IH. }
  exact (compatible _ _ _ cached C).
Qed.
End SqNextPins.
