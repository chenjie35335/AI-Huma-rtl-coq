From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.

From Huma Require Import HumaDutReadZero HumaDutArb.
Import ReadZero Arb.
From Huma Require Import HumaDutStqDataPath.
Import StqDataPath.
From Huma Require Import HumaDutStqDataLive.

From Huma Require Import HumaDutWbRobMask HumaDutCsrPathBypassCache HumaDutResult HumaDutResultCheck HumaDutNpcDeepLdIqPrf.
From Huma Require HumaDutGprPermitPins.
From Huma Require Import HumaDutNpcDeepLdIqForwardPins HumaDutPipelineLoadPrfPort.
Module PipelineLoadBypass.
Import NpcDeepLdIqForwardPins.
Definition p0:=Route (pt 46255 408 95) (pt 46256 505 507) [
 Path (pt 46101 402 482) (pt 46102 405 148) (pt 46194 408 94) (pt 46195 458 205);
 Path (pt 46098 402 481) (pt 46099 405 147) (pt 46192 408 93) (pt 46193 456 576);
 Path (pt 46096 402 480) (pt 46097 405 146) (pt 46190 408 92) (pt 46191 454 443);
 Path (pt 46094 402 479) (pt 46095 405 145) (pt 46188 408 91) (pt 46189 452 663);
 Path (pt 46092 402 478) (pt 46093 405 144) (pt 46186 408 90) (pt 46187 451 626);
 Path (pt 46090 402 477) (pt 46091 405 143) (pt 46184 408 89) (pt 46185 450 9);
 Path (pt 46088 402 476) (pt 46089 405 142) (pt 46182 408 88) (pt 46183 446 198);
 Path (pt 46086 402 475) (pt 46087 405 141) (pt 46180 408 87) (pt 46181 442 504);
 Path (pt 46084 402 474) (pt 46085 405 140) (pt 46178 408 86) (pt 46179 440 37);
 Path (pt 46082 402 473) (pt 46083 405 139) (pt 46176 408 85) (pt 46177 436 351);
 Path (pt 46080 402 472) (pt 46081 405 138) (pt 46174 408 84) (pt 46175 433 39);
 Path (pt 46077 402 471) (pt 46078 405 137) (pt 46172 408 83) (pt 46173 429 83);
 Path (pt 46075 402 470) (pt 46076 405 136) (pt 46168 408 82) (pt 46169 426 102);
 Path (pt 46073 402 469) (pt 46074 405 135) (pt 46166 408 81) (pt 46167 419 924);
 Path (pt 46071 402 468) (pt 46072 405 134) (pt 46164 408 80) (pt 46165 418 89);
 Path (pt 46069 402 467) (pt 46070 405 133) (pt 46162 408 79) (pt 46163 416 430);
 Path (pt 46067 402 466) (pt 46068 405 132) (pt 46160 408 78) (pt 46161 415 38);
 Path (pt 46065 402 465) (pt 46066 405 131) (pt 46159 408 77) (pt 46159 408 77)] [
 Path (pt 46157 503 789) (pt 46158 504 534) (pt 46249 623 60) (pt 46250 643 376);
 Path (pt 46155 503 832) (pt 46156 504 576) (pt 46247 623 23) (pt 46248 642 466);
 Path (pt 46153 503 875) (pt 46154 504 618) (pt 46245 622 508) (pt 46246 641 276);
 Path (pt 46151 504 162) (pt 46152 504 660) (pt 46243 622 471) (pt 46244 624 1079);
 Path (pt 46149 402 505) (pt 46150 405 171) (pt 46241 409 10) (pt 46242 473 286);
 Path (pt 46147 402 504) (pt 46148 405 170) (pt 46239 409 9) (pt 46240 470 783);
 Path (pt 46145 402 503) (pt 46146 405 169) (pt 46237 409 8) (pt 46238 466 707);
 Path (pt 46143 402 502) (pt 46144 405 168) (pt 46235 409 7) (pt 46236 465 61);
 Path (pt 46140 402 501) (pt 46141 405 167) (pt 46233 409 6) (pt 46234 463 66);
 Path (pt 46138 402 500) (pt 46139 405 166) (pt 46231 409 5) (pt 46232 458 206);
 Path (pt 46136 402 499) (pt 46137 405 165) (pt 46229 409 4) (pt 46230 456 577);
 Path (pt 46134 402 498) (pt 46135 405 164) (pt 46226 409 3) (pt 46228 454 444);
 Path (pt 46132 402 497) (pt 46133 405 163) (pt 46224 409 2) (pt 46225 452 664);
 Path (pt 46130 402 496) (pt 46131 405 162) (pt 46222 409 1) (pt 46223 451 627);
 Path (pt 46128 402 495) (pt 46129 405 161) (pt 46220 409 0) (pt 46221 450 10);
 Path (pt 46126 402 494) (pt 46127 405 160) (pt 46218 408 107) (pt 46219 446 199);
 Path (pt 46124 402 493) (pt 46125 405 159) (pt 46216 408 106) (pt 46217 442 505);
 Path (pt 46122 402 492) (pt 46123 405 158) (pt 46214 408 105) (pt 46215 440 38);
 Path (pt 46119 402 491) (pt 46120 405 157) (pt 46212 408 104) (pt 46213 436 352);
 Path (pt 46117 402 490) (pt 46118 405 156) (pt 46210 408 103) (pt 46211 433 40);
 Path (pt 46115 402 489) (pt 46116 405 155) (pt 46208 408 102) (pt 46209 429 84);
 Path (pt 46113 402 488) (pt 46114 405 154) (pt 46206 408 101) (pt 46207 426 103);
 Path (pt 46111 402 487) (pt 46112 405 153) (pt 46204 408 100) (pt 46205 419 925);
 Path (pt 46109 402 486) (pt 46110 405 152) (pt 46202 408 99) (pt 46203 418 90);
 Path (pt 46107 402 485) (pt 46108 405 151) (pt 46200 408 98) (pt 46201 416 431);
 Path (pt 46105 402 484) (pt 46106 405 150) (pt 46198 408 97) (pt 46199 415 39);
 Path (pt 46103 402 483) (pt 46104 405 149) (pt 46196 408 96) (pt 46196 408 96)].
Definition p1:=Route (pt 46448 429 16) (pt 46449 505 508) [
 Path (pt 46295 419 852) (pt 46296 426 34) (pt 46387 429 15) (pt 46388 475 112);
 Path (pt 46293 419 851) (pt 46294 426 33) (pt 46385 429 14) (pt 46386 473 282);
 Path (pt 46291 419 850) (pt 46292 426 32) (pt 46383 429 13) (pt 46384 470 779);
 Path (pt 46289 419 849) (pt 46290 426 31) (pt 46381 429 12) (pt 46382 466 703);
 Path (pt 46287 419 848) (pt 46288 426 30) (pt 46379 429 11) (pt 46380 465 57);
 Path (pt 46285 419 847) (pt 46286 426 29) (pt 46377 429 10) (pt 46378 463 62);
 Path (pt 46283 419 846) (pt 46284 426 28) (pt 46375 429 9) (pt 46376 458 201);
 Path (pt 46281 419 845) (pt 46282 426 27) (pt 46373 429 8) (pt 46374 456 572);
 Path (pt 46279 419 844) (pt 46280 426 26) (pt 46371 429 7) (pt 46372 454 439);
 Path (pt 46277 419 843) (pt 46278 426 25) (pt 46369 429 6) (pt 46370 452 659);
 Path (pt 46275 419 842) (pt 46276 426 24) (pt 46367 429 5) (pt 46368 451 622);
 Path (pt 46273 419 841) (pt 46274 426 23) (pt 46365 429 4) (pt 46366 450 5);
 Path (pt 46270 419 840) (pt 46272 426 22) (pt 46363 429 3) (pt 46364 446 194);
 Path (pt 46268 419 839) (pt 46269 426 21) (pt 46360 429 2) (pt 46362 442 500);
 Path (pt 46266 419 838) (pt 46267 426 20) (pt 46358 429 1) (pt 46359 440 33);
 Path (pt 46264 419 837) (pt 46265 426 19) (pt 46356 429 0) (pt 46357 436 347);
 Path (pt 46262 419 836) (pt 46263 426 18) (pt 46354 428 212) (pt 46355 433 34);
 Path (pt 46260 419 835) (pt 46261 426 17) (pt 46353 428 211) (pt 46353 428 211)] [
 Path (pt 46351 503 790) (pt 46352 504 535) (pt 46442 623 61) (pt 46443 643 377);
 Path (pt 46349 503 833) (pt 46350 504 577) (pt 46440 623 24) (pt 46441 642 467);
 Path (pt 46347 503 876) (pt 46348 504 619) (pt 46438 622 509) (pt 46439 641 277);
 Path (pt 46345 504 163) (pt 46346 504 661) (pt 46436 622 472) (pt 46437 624 1080);
 Path (pt 46343 419 875) (pt 46344 426 57) (pt 46434 429 39) (pt 46435 486 177);
 Path (pt 46341 419 874) (pt 46342 426 56) (pt 46432 429 38) (pt 46433 484 23);
 Path (pt 46339 419 873) (pt 46340 426 55) (pt 46430 429 37) (pt 46431 482 623);
 Path (pt 46337 419 872) (pt 46338 426 54) (pt 46428 429 36) (pt 46429 481 741);
 Path (pt 46335 419 871) (pt 46336 426 53) (pt 46426 429 35) (pt 46427 478 20);
 Path (pt 46332 419 870) (pt 46334 426 52) (pt 46424 429 34) (pt 46425 475 113);
 Path (pt 46330 419 869) (pt 46331 426 51) (pt 46422 429 33) (pt 46423 473 283);
 Path (pt 46328 419 868) (pt 46329 426 50) (pt 46420 429 32) (pt 46421 470 780);
 Path (pt 46326 419 867) (pt 46327 426 49) (pt 46418 429 31) (pt 46419 466 704);
 Path (pt 46324 419 866) (pt 46325 426 48) (pt 46415 429 30) (pt 46416 465 58);
 Path (pt 46322 419 865) (pt 46323 426 47) (pt 46413 429 29) (pt 46414 463 63);
 Path (pt 46320 419 864) (pt 46321 426 46) (pt 46411 429 28) (pt 46412 458 202);
 Path (pt 46318 419 863) (pt 46319 426 45) (pt 46409 429 27) (pt 46410 456 573);
 Path (pt 46316 419 862) (pt 46317 426 44) (pt 46407 429 26) (pt 46408 454 440);
 Path (pt 46314 419 861) (pt 46315 426 43) (pt 46405 429 25) (pt 46406 452 660);
 Path (pt 46312 419 860) (pt 46313 426 42) (pt 46403 429 24) (pt 46404 451 623);
 Path (pt 46310 419 859) (pt 46311 426 41) (pt 46401 429 23) (pt 46402 450 6);
 Path (pt 46308 419 858) (pt 46309 426 40) (pt 46399 429 22) (pt 46400 446 195);
 Path (pt 46306 419 857) (pt 46307 426 39) (pt 46397 429 21) (pt 46398 442 501);
 Path (pt 46304 419 856) (pt 46305 426 38) (pt 46395 429 20) (pt 46396 440 34);
 Path (pt 46301 419 855) (pt 46303 426 37) (pt 46393 429 19) (pt 46394 436 348);
 Path (pt 46299 419 854) (pt 46300 426 36) (pt 46391 429 18) (pt 46392 433 35);
 Path (pt 46297 419 853) (pt 46298 426 35) (pt 46390 429 17) (pt 46390 429 17)].
Definition p2:=Route (pt 46642 449 51) (pt 46643 505 509) [
 Path (pt 46487 442 428) (pt 46488 446 126) (pt 46580 449 50) (pt 46581 487 213);
 Path (pt 46485 442 427) (pt 46486 446 125) (pt 46578 449 49) (pt 46579 486 173);
 Path (pt 46483 442 426) (pt 46484 446 124) (pt 46576 449 48) (pt 46577 484 19);
 Path (pt 46481 442 425) (pt 46482 446 123) (pt 46574 449 47) (pt 46575 482 619);
 Path (pt 46479 442 424) (pt 46480 446 122) (pt 46572 449 46) (pt 46573 481 737);
 Path (pt 46477 442 423) (pt 46478 446 121) (pt 46570 449 45) (pt 46571 478 16);
 Path (pt 46475 442 422) (pt 46476 446 120) (pt 46568 449 44) (pt 46569 475 108);
 Path (pt 46473 442 421) (pt 46474 446 119) (pt 46566 449 43) (pt 46567 473 278);
 Path (pt 46471 442 420) (pt 46472 446 118) (pt 46564 449 42) (pt 46565 470 775);
 Path (pt 46469 442 419) (pt 46470 446 117) (pt 46562 449 41) (pt 46563 466 699);
 Path (pt 46467 442 418) (pt 46468 446 116) (pt 46560 449 40) (pt 46561 465 53);
 Path (pt 46465 442 417) (pt 46466 446 115) (pt 46558 449 39) (pt 46559 463 58);
 Path (pt 46463 442 416) (pt 46464 446 114) (pt 46556 449 38) (pt 46557 458 197);
 Path (pt 46461 442 415) (pt 46462 446 113) (pt 46554 449 37) (pt 46555 456 568);
 Path (pt 46458 442 414) (pt 46459 446 112) (pt 46552 449 36) (pt 46553 454 435);
 Path (pt 46456 442 413) (pt 46457 446 111) (pt 46549 449 35) (pt 46550 452 655);
 Path (pt 46454 442 412) (pt 46455 446 110) (pt 46547 449 34) (pt 46548 451 617);
 Path (pt 46452 442 411) (pt 46453 446 109) (pt 46546 449 33) (pt 46546 449 33)] [
 Path (pt 46544 503 791) (pt 46545 504 536) (pt 46636 623 62) (pt 46637 643 378);
 Path (pt 46542 503 834) (pt 46543 504 578) (pt 46634 623 25) (pt 46635 642 468);
 Path (pt 46540 503 877) (pt 46541 504 620) (pt 46632 622 510) (pt 46633 641 278);
 Path (pt 46538 504 164) (pt 46539 504 662) (pt 46630 622 473) (pt 46631 624 1081);
 Path (pt 46536 442 451) (pt 46537 446 149) (pt 46627 449 74) (pt 46629 502 843);
 Path (pt 46534 442 450) (pt 46535 446 148) (pt 46625 449 73) (pt 46626 502 276);
 Path (pt 46531 442 449) (pt 46532 446 147) (pt 46623 449 72) (pt 46624 501 555);
 Path (pt 46529 442 448) (pt 46530 446 146) (pt 46621 449 71) (pt 46622 501 145);
 Path (pt 46527 442 447) (pt 46528 446 145) (pt 46619 449 70) (pt 46620 493 56);
 Path (pt 46525 442 446) (pt 46526 446 144) (pt 46617 449 69) (pt 46618 487 214);
 Path (pt 46523 442 445) (pt 46524 446 143) (pt 46615 449 68) (pt 46616 486 174);
 Path (pt 46520 442 444) (pt 46521 446 142) (pt 46613 449 67) (pt 46614 484 20);
 Path (pt 46518 442 443) (pt 46519 446 141) (pt 46611 449 66) (pt 46612 482 620);
 Path (pt 46516 442 442) (pt 46517 446 140) (pt 46609 449 65) (pt 46610 481 738);
 Path (pt 46514 442 441) (pt 46515 446 139) (pt 46606 449 64) (pt 46608 478 17);
 Path (pt 46512 442 440) (pt 46513 446 138) (pt 46604 449 63) (pt 46605 475 109);
 Path (pt 46510 442 439) (pt 46511 446 137) (pt 46602 449 62) (pt 46603 473 279);
 Path (pt 46508 442 438) (pt 46509 446 136) (pt 46600 449 61) (pt 46601 470 776);
 Path (pt 46506 442 437) (pt 46507 446 135) (pt 46598 449 60) (pt 46599 466 700);
 Path (pt 46504 442 436) (pt 46505 446 134) (pt 46596 449 59) (pt 46597 465 54);
 Path (pt 46502 442 435) (pt 46503 446 133) (pt 46594 449 58) (pt 46595 463 59);
 Path (pt 46500 442 434) (pt 46501 446 132) (pt 46592 449 57) (pt 46593 458 198);
 Path (pt 46498 442 433) (pt 46499 446 131) (pt 46590 449 56) (pt 46591 456 569);
 Path (pt 46496 442 432) (pt 46497 446 130) (pt 46588 449 55) (pt 46589 454 436);
 Path (pt 46494 442 431) (pt 46495 446 129) (pt 46586 449 54) (pt 46587 452 656);
 Path (pt 46492 442 430) (pt 46493 446 128) (pt 46584 449 53) (pt 46585 451 618);
 Path (pt 46489 442 429) (pt 46490 446 127) (pt 46583 449 52) (pt 46583 449 52)].
Definition p3:=Route (pt 46834 462 106) (pt 46835 505 510) [
 Path (pt 46681 456 496) (pt 46683 458 129) (pt 46774 462 105) (pt 46775 503 736);
 Path (pt 46679 456 495) (pt 46680 458 128) (pt 46771 462 104) (pt 46773 502 839);
 Path (pt 46677 456 494) (pt 46678 458 127) (pt 46769 462 103) (pt 46770 502 272);
 Path (pt 46675 456 493) (pt 46676 458 126) (pt 46767 462 102) (pt 46768 501 551);
 Path (pt 46673 456 492) (pt 46674 458 125) (pt 46765 462 101) (pt 46766 501 141);
 Path (pt 46671 456 491) (pt 46672 458 124) (pt 46763 462 100) (pt 46764 493 52);
 Path (pt 46669 456 490) (pt 46670 458 123) (pt 46761 462 99) (pt 46762 487 209);
 Path (pt 46667 456 489) (pt 46668 458 122) (pt 46759 462 98) (pt 46760 486 169);
 Path (pt 46665 456 488) (pt 46666 458 121) (pt 46757 462 97) (pt 46758 484 15);
 Path (pt 46663 456 487) (pt 46664 458 120) (pt 46755 462 96) (pt 46756 482 615);
 Path (pt 46661 456 486) (pt 46662 458 119) (pt 46753 462 95) (pt 46754 481 733);
 Path (pt 46659 456 485) (pt 46660 458 118) (pt 46751 462 94) (pt 46752 478 12);
 Path (pt 46657 456 484) (pt 46658 458 117) (pt 46749 462 93) (pt 46750 475 104);
 Path (pt 46655 456 483) (pt 46656 458 116) (pt 46747 462 92) (pt 46748 473 274);
 Path (pt 46653 456 482) (pt 46654 458 115) (pt 46745 462 91) (pt 46746 470 771);
 Path (pt 46650 456 481) (pt 46652 458 114) (pt 46743 462 90) (pt 46744 466 695);
 Path (pt 46648 456 480) (pt 46649 458 113) (pt 46740 462 89) (pt 46742 465 48);
 Path (pt 46646 456 479) (pt 46647 458 112) (pt 46739 462 88) (pt 46739 462 88)] [
 Path (pt 46737 503 792) (pt 46738 504 537) (pt 46829 623 63) (pt 46830 643 379);
 Path (pt 46735 503 835) (pt 46736 504 579) (pt 46826 623 26) (pt 46827 642 469);
 Path (pt 46733 503 878) (pt 46734 504 621) (pt 46824 622 511) (pt 46825 641 279);
 Path (pt 46731 504 165) (pt 46732 504 663) (pt 46822 622 474) (pt 46823 624 1082);
 Path (pt 46729 456 519) (pt 46730 458 152) (pt 46820 463 14) (pt 46821 512 93);
 Path (pt 46727 456 518) (pt 46728 458 151) (pt 46818 463 13) (pt 46819 510 1148);
 Path (pt 46725 456 517) (pt 46726 458 150) (pt 46816 463 12) (pt 46817 508 461);
 Path (pt 46723 456 516) (pt 46724 458 149) (pt 46814 463 11) (pt 46815 505 463);
 Path (pt 46721 456 515) (pt 46722 458 148) (pt 46812 463 10) (pt 46813 504 489);
 Path (pt 46719 456 514) (pt 46720 458 147) (pt 46810 463 9) (pt 46811 503 737);
 Path (pt 46717 456 513) (pt 46718 458 146) (pt 46808 463 8) (pt 46809 502 840);
 Path (pt 46715 456 512) (pt 46716 458 145) (pt 46806 463 7) (pt 46807 502 273);
 Path (pt 46712 456 511) (pt 46714 458 144) (pt 46804 463 6) (pt 46805 501 552);
 Path (pt 46710 456 510) (pt 46711 458 143) (pt 46802 463 5) (pt 46803 501 142);
 Path (pt 46708 456 509) (pt 46709 458 142) (pt 46800 463 4) (pt 46801 493 53);
 Path (pt 46706 456 508) (pt 46707 458 141) (pt 46798 463 3) (pt 46799 487 210);
 Path (pt 46704 456 507) (pt 46705 458 140) (pt 46795 463 2) (pt 46796 486 170);
 Path (pt 46702 456 506) (pt 46703 458 139) (pt 46793 463 1) (pt 46794 484 16);
 Path (pt 46700 456 505) (pt 46701 458 138) (pt 46791 463 0) (pt 46792 482 616);
 Path (pt 46698 456 504) (pt 46699 458 137) (pt 46789 462 114) (pt 46790 481 734);
 Path (pt 46696 456 503) (pt 46697 458 136) (pt 46787 462 113) (pt 46788 478 13);
 Path (pt 46694 456 502) (pt 46695 458 135) (pt 46785 462 112) (pt 46786 475 105);
 Path (pt 46692 456 501) (pt 46693 458 134) (pt 46783 462 111) (pt 46784 473 275);
 Path (pt 46690 456 500) (pt 46691 458 133) (pt 46781 462 110) (pt 46782 470 772);
 Path (pt 46688 456 499) (pt 46689 458 132) (pt 46779 462 109) (pt 46780 466 696);
 Path (pt 46686 456 498) (pt 46687 458 131) (pt 46777 462 108) (pt 46778 465 49);
 Path (pt 46684 456 497) (pt 46685 458 130) (pt 46776 462 107) (pt 46776 462 107)].
Definition pages:=map Z.to_nat [402;405;408;409;415;416;418;419;426;428;429;433;436;440;442;446;449;450;451;452;454;456;458;462;463;465;466;470;473;475;478;481;482;484;486;487;493;501;502;503;504;505;508;510;512;622;623;624;641;642;643;644].
Definition select u:=nth u [p0;p1;p2;p3] p0.
Definition source7 u:=t (NpcDeepLdIqPrf.arg (PipelineLoadPrfPort.lane u)) 165 151.
Definition byp u:=NpcDeepLdIqPrf.byp (PipelineLoadPrfPort.lane u).
Definition outp u:=NpcDeepLdIqPrf.src (PipelineLoadPrfPort.lane u).
Definition ok f u:=test f (source7 u) (byp u) (outp u) (select u).
Local Definition bitmap := Eval vm_compute in map (fun i=>existsb (Nat.eqb i) pages) (seq 0 651).
Local Lemma checked_bitmap: let f:=ResultCheck.cache bitmap in
 forallb (fun u=>ok f u) (seq 0 4)=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma stages_ext (f g:ResultCheck.lookup_fn) s cs ps :
 (forall a b,f a b=g a b) ->
 CsrPathBypassCache.stages f s cs ps=CsrPathBypassCache.stages g s cs ps.
Proof.
 intros H. revert ps. induction cs as [|c cs IH];intros [|p ps];try reflexivity.
 cbn [CsrPathBypassCache.stages]. rewrite IH.
 unfold CsrPathBypassCache.test,CsrPathBypassCache.combine,CsrPathBypassCache.at_pin,HumaDutGprPermitPins.GprPermitFast.drives_b.
 destruct ps;now rewrite !H.
Qed.
Local Lemma ok_ext (f g:ResultCheck.lookup_fn) u :
 (forall a b,f a b=g a b) -> ok f u=ok g u.
Proof.
 intros H. unfold ok,test,ResultCheck.drives_b. now rewrite !(stages_ext f g _ _ _ H),!H.
Qed.
Local Lemma grid_ext (f g:ResultCheck.lookup_fn) ns :
 (forall a b,f a b=g a b) ->
 forallb (fun u=>ok f u) ns =
 forallb (fun u=>ok g u) ns.
Proof.
 intros H. induction ns as [|u ns IH];[reflexivity|].
 cbn [forallb]. now rewrite !(ok_ext f g _ H),IH.
Qed.
Lemma checked: let f:=WbRobMask.cache NpcDeepLdIqForwardPins.pages in
 forallb (fun u=>ok f u) (seq 0 4)=true.
Proof.
 cbv zeta. rewrite (grid_ext _ (ResultCheck.cache bitmap)).
 - exact checked_bitmap.
 - intros a i. rewrite WbRobMask.cache_ok,ResultCheck.cache_ok. reflexivity.
Qed.
End PipelineLoadBypass.
