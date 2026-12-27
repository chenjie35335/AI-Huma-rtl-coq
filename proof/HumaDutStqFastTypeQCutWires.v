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
 HumaDutReclaim HumaDutCsrIrq HumaDutSqNextPins HumaDutLoadAddress HumaDutArbBus HumaDutStqTrace
 HumaDutReadRoute.
From Huma Require Import HumaDutSqCursor HumaDutStqUpdate HumaDutSqNextCert HumaDutStqDataForward HumaDutArbMarks HumaDutStqDataPath HumaDutRobDoneTally.
Import Stq StqWrite.
From Huma Require Import HumaDutNpcNextGates HumaDutNpcNextExpect HumaDutNpcNextCarry
 HumaDutNpcNextTable HumaDutNpcNextPort HumaDutWbRobCommit HumaDutSqNextWb HumaDutSqNextFields
 HumaDutSqNextEntries HumaDutRobDoneProgress.
From Huma Require Import HumaDutStqCommit HumaDutNpc HumaDutLdEnable HumaDutSqNextGeneration.

From Huma Require Import HumaDutLdOwnerClass HumaDutRobDoneOffers.

From Huma Require Import HumaDutMemReadyStore HumaDutMemReadyRing.


From Huma Require Import HumaDutStqArray.

From Huma Require Import HumaDutStqFastTypeQPins.
From Huma Require Import HumaDutStqFastTypeQIdCert.
From Huma Require Import HumaDutRobDoneDispatch.
From Huma Require Import HumaDutRobDoneSend.

From Huma Require HumaStoreChecker.

From Huma Require Import HumaDutSqNextWbPins HumaDutStqArray HumaDutStqRead HumaDutSqWbd HumaDutReadTree.



From Huma Require Import HumaDutRobDoneRecovery HumaDutRobDoneCapacity.
From Huma Require Import HumaDutNpcNextPacket HumaDutNpcDeepLaunch HumaDutNpcDeepRelay
 HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextDispatch.

From Huma Require Import HumaDutRobDoneStep HumaDutRobDoneOrigin HumaDutRobDoneSpan
 HumaDutRobDoneOccupancy HumaDutSqPrefix.
From Huma Require Import HumaDutWbRobIngress.

From Huma Require Import HumaStore HumaDutSqGates.
From Huma Require Import HumaDutRobDoneSurvival.




From Huma Require Import HumaDutRobDoneGrant.
From Huma Require Import HumaDutIrqWindow.






From Huma Require Import HumaDutRobDoneRoom.


Module StqFastTypeQCutWires.
Import StqUpdate StqFastTypeQIdCert StqFastTypeQPins.
Definition gates:=[[(Pin 247239 856 729);(Pin 280273 478 396);(Pin 280272 482 181);(Pin 280271 483 518);(Pin 280270 484 463);(Pin 280269 486 619);(Pin 280268 491 436);(Pin 280267 500 288);(Pin 280266 501 387)];
[(Pin 247547 856 1037);(Pin 280265 478 395);(Pin 280264 482 180);(Pin 280263 483 517);(Pin 280262 484 462);(Pin 280261 486 618);(Pin 280260 491 435);(Pin 280259 500 287);(Pin 280258 501 386)];
[(Pin 247855 856 1345);(Pin 280257 478 394);(Pin 280256 482 179);(Pin 280255 483 516);(Pin 280254 484 461);(Pin 280253 486 617);(Pin 280252 491 434);(Pin 280251 500 286);(Pin 280250 501 385)];
[(Pin 248163 857 96);(Pin 280249 478 393);(Pin 280248 482 178);(Pin 280247 483 515);(Pin 280246 484 460);(Pin 280245 486 616);(Pin 280244 491 433);(Pin 280243 500 285);(Pin 280242 501 384)];
[(Pin 248471 857 404);(Pin 280241 478 392);(Pin 280240 482 177);(Pin 280238 483 514);(Pin 280237 484 459);(Pin 280236 486 615);(Pin 280235 491 432);(Pin 280234 500 284);(Pin 280233 501 383)];
[(Pin 248779 857 712);(Pin 280232 478 391);(Pin 280230 482 176);(Pin 280229 483 513);(Pin 280228 484 458);(Pin 280227 486 614);(Pin 280226 491 431);(Pin 280225 500 283);(Pin 280223 501 382)];
[(Pin 248919 857 852);(Pin 280222 478 390);(Pin 280221 482 175);(Pin 280220 483 512);(Pin 280219 484 457);(Pin 280218 486 613);(Pin 280217 491 430);(Pin 280216 500 282);(Pin 280215 501 381)];
[(Pin 248947 857 880);(Pin 280214 478 389);(Pin 280211 482 174);(Pin 280210 483 511);(Pin 280209 484 456);(Pin 280208 486 612);(Pin 280207 491 429);(Pin 280206 500 281);(Pin 280205 501 380)];
[(Pin 248975 857 908);(Pin 280203 478 388);(Pin 280202 482 173);(Pin 280201 483 510);(Pin 280200 484 455);(Pin 280199 486 611);(Pin 280198 491 428);(Pin 280197 500 280);(Pin 280196 501 379)];
[(Pin 249003 857 936);(Pin 280195 478 387);(Pin 280194 482 172);(Pin 280192 483 509);(Pin 280191 484 454);(Pin 280190 486 610);(Pin 280189 491 427);(Pin 280188 500 279);(Pin 280187 501 378)];
[(Pin 247267 856 757);(Pin 280186 478 386);(Pin 280184 482 171);(Pin 280183 483 508);(Pin 280182 484 453);(Pin 280181 486 609);(Pin 280180 491 426);(Pin 280179 500 278);(Pin 280177 501 377)];
[(Pin 247295 856 785);(Pin 280176 478 385);(Pin 280175 482 170);(Pin 280174 483 507);(Pin 280173 484 452);(Pin 280172 486 608);(Pin 280171 491 425);(Pin 280170 500 277);(Pin 280169 501 376)];
[(Pin 247323 856 813);(Pin 280168 478 384);(Pin 280166 482 169);(Pin 280165 483 506);(Pin 280164 484 451);(Pin 280163 486 607);(Pin 280162 491 424);(Pin 280161 500 276);(Pin 280160 501 375)];
[(Pin 247351 856 841);(Pin 280158 478 383);(Pin 280157 482 168);(Pin 280156 483 505);(Pin 280155 484 450);(Pin 280154 486 606);(Pin 280153 491 423);(Pin 280152 500 275);(Pin 280151 501 374)];
[(Pin 247379 856 869);(Pin 280150 478 382);(Pin 280149 482 167);(Pin 280148 483 504);(Pin 280147 484 449);(Pin 280146 486 605);(Pin 280145 491 422);(Pin 280144 500 274);(Pin 280143 501 373)];
[(Pin 247407 856 897);(Pin 280142 478 381);(Pin 280140 482 166);(Pin 280139 483 503);(Pin 280138 484 448);(Pin 280137 486 604);(Pin 280136 491 421);(Pin 280135 500 273);(Pin 280133 501 372)];
[(Pin 247435 856 925);(Pin 280132 478 380);(Pin 280131 482 165);(Pin 280130 483 502);(Pin 280129 484 447);(Pin 280128 486 603);(Pin 280127 491 420);(Pin 280126 500 272);(Pin 280125 501 371)];
[(Pin 247463 856 953);(Pin 280124 478 379);(Pin 280123 482 164);(Pin 280122 483 501);(Pin 280121 484 446);(Pin 280120 486 602);(Pin 280119 491 419);(Pin 280118 500 271);(Pin 280117 501 370)];
[(Pin 247491 856 981);(Pin 280115 478 378);(Pin 280114 482 163);(Pin 280113 483 500);(Pin 280112 484 445);(Pin 280111 486 601);(Pin 280110 491 418);(Pin 280109 500 270);(Pin 280107 501 369)];
[(Pin 247519 856 1009);(Pin 280106 478 377);(Pin 280105 482 162);(Pin 280104 483 499);(Pin 280103 484 444);(Pin 280102 486 600);(Pin 280101 491 417);(Pin 280100 500 269);(Pin 280099 501 368)];
[(Pin 247575 856 1065);(Pin 280098 478 376);(Pin 280097 482 161);(Pin 280096 483 498);(Pin 280095 484 443);(Pin 280094 486 599);(Pin 280093 491 416);(Pin 280092 500 268);(Pin 280090 501 367)];
[(Pin 247603 856 1093);(Pin 280089 478 375);(Pin 280088 482 160);(Pin 280087 483 497);(Pin 280086 484 442);(Pin 280085 486 598);(Pin 280084 491 415);(Pin 280081 500 267);(Pin 280080 501 366)];
[(Pin 247631 856 1121);(Pin 280079 478 374);(Pin 280078 482 159);(Pin 280077 483 496);(Pin 280076 484 441);(Pin 280075 486 597);(Pin 280073 491 414);(Pin 280072 500 266);(Pin 280071 501 365)];
[(Pin 247659 856 1149);(Pin 280070 478 373);(Pin 280069 482 158);(Pin 280068 483 495);(Pin 280067 484 440);(Pin 280066 486 596);(Pin 280065 491 413);(Pin 280064 500 265);(Pin 280063 501 364)];
[(Pin 247687 856 1177);(Pin 280062 478 372);(Pin 280061 482 157);(Pin 280060 483 494);(Pin 280059 484 439);(Pin 280058 486 595);(Pin 280056 491 412);(Pin 280055 500 264);(Pin 280054 501 363)];
[(Pin 247715 856 1205);(Pin 280053 478 371);(Pin 280052 482 156);(Pin 280051 483 493);(Pin 280050 484 438);(Pin 280047 486 594);(Pin 280046 491 411);(Pin 280045 500 263);(Pin 280044 501 362)];
[(Pin 247743 856 1233);(Pin 280043 478 370);(Pin 280042 482 155);(Pin 280041 483 492);(Pin 280039 484 437);(Pin 280038 486 593);(Pin 280037 491 410);(Pin 280036 500 262);(Pin 280035 501 361)];
[(Pin 247771 856 1261);(Pin 280034 478 369);(Pin 280033 482 154);(Pin 280032 483 491);(Pin 280031 484 436);(Pin 280030 486 592);(Pin 280029 491 409);(Pin 280028 500 261);(Pin 280027 501 360)];
[(Pin 247799 856 1289);(Pin 280026 478 368);(Pin 280025 482 153);(Pin 280024 483 490);(Pin 280023 484 435);(Pin 280022 486 591);(Pin 280021 491 408);(Pin 280020 500 260);(Pin 280019 501 359)];
[(Pin 247827 856 1317);(Pin 280018 478 367);(Pin 280017 482 152);(Pin 280015 483 489);(Pin 280014 484 434);(Pin 280013 486 590);(Pin 280012 491 407);(Pin 280011 500 259);(Pin 280010 501 358)];
[(Pin 247883 856 1373);(Pin 280009 478 366);(Pin 280006 482 151);(Pin 280005 483 488);(Pin 280004 484 433);(Pin 280003 486 589);(Pin 280002 491 406);(Pin 280001 500 258);(Pin 279999 501 357)];
[(Pin 247911 856 1401);(Pin 279998 478 365);(Pin 279997 482 150);(Pin 279996 483 487);(Pin 279995 484 432);(Pin 279994 486 588);(Pin 279993 491 405);(Pin 279992 500 257);(Pin 279991 501 356)];
[(Pin 247939 856 1429);(Pin 279990 478 364);(Pin 279989 482 149);(Pin 279988 483 486);(Pin 279987 484 431);(Pin 279986 486 587);(Pin 279985 491 404);(Pin 279984 500 256);(Pin 279983 501 355)];
[(Pin 247967 856 1457);(Pin 279981 478 363);(Pin 279980 482 148);(Pin 279979 483 485);(Pin 279978 484 430);(Pin 279977 486 586);(Pin 279976 491 403);(Pin 279975 500 255);(Pin 279973 501 354)];
[(Pin 247995 856 1485);(Pin 279972 478 362);(Pin 279971 482 147);(Pin 279970 483 484);(Pin 279969 484 429);(Pin 279968 486 585);(Pin 279966 491 402);(Pin 279965 500 254);(Pin 279964 501 353)];
[(Pin 248023 856 1513);(Pin 279963 478 361);(Pin 279962 482 146);(Pin 279961 483 483);(Pin 279960 484 428);(Pin 279959 486 584);(Pin 279958 491 401);(Pin 279957 500 253);(Pin 279956 501 352)];
[(Pin 248051 856 1541);(Pin 279955 478 360);(Pin 279954 482 145);(Pin 279953 483 482);(Pin 279952 484 427);(Pin 279951 486 583);(Pin 279950 491 400);(Pin 279948 500 252);(Pin 279947 501 351)];
[(Pin 248079 857 12);(Pin 279946 478 359);(Pin 279945 482 144);(Pin 279944 483 481);(Pin 279943 484 426);(Pin 279942 486 582);(Pin 279939 491 399);(Pin 279938 500 251);(Pin 279937 501 350)];
[(Pin 248107 857 40);(Pin 279936 478 358);(Pin 279935 482 143);(Pin 279934 483 480);(Pin 279933 484 425);(Pin 279932 486 581);(Pin 279931 491 398);(Pin 279930 500 250);(Pin 279928 501 349)];
[(Pin 248135 857 68);(Pin 279927 478 357);(Pin 279926 482 142);(Pin 279925 483 479);(Pin 279924 484 424);(Pin 279923 486 580);(Pin 279922 491 397);(Pin 279921 500 249);(Pin 279920 501 348)];
[(Pin 248191 857 124);(Pin 279919 478 356);(Pin 279918 482 141);(Pin 279917 483 478);(Pin 279916 484 423);(Pin 279915 486 579);(Pin 279914 491 396);(Pin 279913 500 248);(Pin 279911 501 347)];
[(Pin 248219 857 152);(Pin 279910 478 355);(Pin 279909 482 140);(Pin 279908 483 477);(Pin 279907 484 422);(Pin 279906 486 578);(Pin 279905 491 395);(Pin 279903 500 247);(Pin 279902 501 346)];
[(Pin 248247 857 180);(Pin 279901 478 354);(Pin 279900 482 139);(Pin 279899 483 476);(Pin 279898 484 421);(Pin 279897 486 577);(Pin 279895 491 394);(Pin 279894 500 246);(Pin 279893 501 345)];
[(Pin 248275 857 208);(Pin 279892 478 353);(Pin 279891 482 138);(Pin 279890 483 475);(Pin 279889 484 420);(Pin 279888 486 576);(Pin 279887 491 393);(Pin 279886 500 245);(Pin 279885 501 344)];
[(Pin 248303 857 236);(Pin 279884 478 352);(Pin 279883 482 137);(Pin 279882 483 474);(Pin 279881 484 419);(Pin 279880 486 575);(Pin 279879 491 392);(Pin 279878 500 244);(Pin 279877 501 343)];
[(Pin 248331 857 264);(Pin 279876 478 351);(Pin 279875 482 136);(Pin 279874 483 473);(Pin 279873 484 418);(Pin 279872 486 574);(Pin 279871 491 391);(Pin 279870 500 243);(Pin 279869 501 342)];
[(Pin 248359 857 292);(Pin 279868 478 350);(Pin 279867 482 135);(Pin 279866 483 472);(Pin 279865 484 417);(Pin 279864 486 573);(Pin 279863 491 390);(Pin 279862 500 242);(Pin 279861 501 341)];
[(Pin 248387 857 320);(Pin 279860 478 349);(Pin 279859 482 134);(Pin 279858 483 471);(Pin 279857 484 416);(Pin 279856 486 572);(Pin 279855 491 389);(Pin 279854 500 241);(Pin 279853 501 340)];
[(Pin 248415 857 348);(Pin 279852 478 348);(Pin 279851 482 133);(Pin 279850 483 470);(Pin 279849 484 415);(Pin 279848 486 571);(Pin 279847 491 388);(Pin 279846 500 240);(Pin 279844 501 339)];
[(Pin 248443 857 376);(Pin 279843 478 347);(Pin 279842 482 132);(Pin 279841 483 469);(Pin 279840 484 414);(Pin 279839 486 570);(Pin 279837 491 387);(Pin 279836 500 239);(Pin 279835 501 338)];
[(Pin 248499 857 432);(Pin 279834 478 346);(Pin 279833 482 131);(Pin 279832 483 468);(Pin 279831 484 413);(Pin 279829 486 569);(Pin 279828 491 386);(Pin 279827 500 238);(Pin 279826 501 337)];
[(Pin 248527 857 460);(Pin 279825 478 345);(Pin 279824 482 130);(Pin 279823 483 467);(Pin 279822 484 412);(Pin 279821 486 568);(Pin 279820 491 385);(Pin 279818 500 237);(Pin 279817 501 336)];
[(Pin 248555 857 488);(Pin 279816 478 344);(Pin 279815 482 129);(Pin 279814 483 466);(Pin 279813 484 411);(Pin 279812 486 567);(Pin 279811 491 384);(Pin 279810 500 236);(Pin 279809 501 335)];
[(Pin 248583 857 516);(Pin 279808 478 343);(Pin 279807 482 128);(Pin 279806 483 465);(Pin 279805 484 410);(Pin 279804 486 566);(Pin 279803 491 383);(Pin 279802 500 235);(Pin 279801 501 334)];
[(Pin 248611 857 544);(Pin 279800 478 342);(Pin 279799 482 127);(Pin 279797 483 464);(Pin 279796 484 409);(Pin 279795 486 565);(Pin 279794 491 382);(Pin 279793 500 234);(Pin 279792 501 333)];
[(Pin 248639 857 572);(Pin 279791 478 341);(Pin 279790 482 126);(Pin 279789 483 463);(Pin 279788 484 408);(Pin 279787 486 564);(Pin 279786 491 381);(Pin 279785 500 233);(Pin 279784 501 332)];
[(Pin 248667 857 600);(Pin 279783 478 340);(Pin 279782 482 125);(Pin 279781 483 462);(Pin 279780 484 407);(Pin 279779 486 563);(Pin 279778 491 380);(Pin 279777 500 232);(Pin 279776 501 331)];
[(Pin 248695 857 628);(Pin 279775 478 339);(Pin 279773 482 124);(Pin 279772 483 461);(Pin 279771 484 406);(Pin 279770 486 562);(Pin 279769 491 379);(Pin 279768 500 231);(Pin 279767 501 330)];
[(Pin 248723 857 656);(Pin 279766 478 338);(Pin 279765 482 123);(Pin 279764 483 460);(Pin 279762 484 405);(Pin 279761 486 561);(Pin 279760 491 378);(Pin 279759 500 230);(Pin 279758 501 329)];
[(Pin 248751 857 684);(Pin 279757 478 337);(Pin 279756 482 122);(Pin 279754 483 459);(Pin 279753 484 404);(Pin 279752 486 560);(Pin 279751 491 377);(Pin 279750 500 229);(Pin 279749 501 328)];
[(Pin 248807 857 740);(Pin 279748 478 336);(Pin 279747 482 121);(Pin 279746 483 458);(Pin 279745 484 403);(Pin 279744 486 559);(Pin 279743 491 376);(Pin 279742 500 228);(Pin 279740 501 327)];
[(Pin 248835 857 768);(Pin 279739 478 335);(Pin 279738 482 120);(Pin 279737 483 457);(Pin 279736 484 402);(Pin 279735 486 558);(Pin 279734 491 375);(Pin 279732 500 227);(Pin 279731 501 326)];
[(Pin 248863 857 796);(Pin 279730 478 334);(Pin 279729 482 119);(Pin 279728 483 456);(Pin 279727 484 401);(Pin 279726 486 557);(Pin 279725 491 374);(Pin 279724 500 226);(Pin 279723 501 325)];
[(Pin 248891 857 824);(Pin 279721 478 333);(Pin 279720 482 118);(Pin 279719 483 455);(Pin 279718 484 400);(Pin 279717 486 556);(Pin 279716 491 373);(Pin 279715 500 225);(Pin 279714 501 324)]].
Definition m q i:=nth i (nth (Z.to_nat q) gates []) nilp.
Definition rhs q i:=VExprCond (ref (fst (ports q i))) (ref (data_pin i)) (ref (m q i)).
Definition check (f:WbRobMask.lookup_fn) q i:=
 let p:=m q (S i) in
 match f (pg p) (ix p) with
 | Some (RV.Eqn k w false None x) => (k =? id p) && (w =? 32) && StqFastTypeQIdCert.same x (RV.resize 32 (rhs q i))
 | _ => false end.
Definition tested f n:=let q:=Z.of_nat n in (id (m q O)=?StqArray.base q) && forallb (check f q) (seq 0 8).
Local Notation memo:=(WbRobMask.cache [478;482;483;484;486;491;500;501;502;856;857]%nat).
Lemma checked_all : (let f:=memo in forallb (tested f) (seq 0 64))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma checked q : 0<=q<64 -> id (m q O)=StqArray.base q /\
 (forall i,(i<8)%nat -> drives (m q (S i)) 32 (rhs q i)).
Proof.
 intro Q. pose proof checked_all as C. cbv zeta in C.
 apply forallb_forall with (x:=Z.to_nat q) in C;[|apply in_seq;lia].
 unfold tested in C. rewrite Z2Nat.id in C by lia. apply andb_true_iff in C as [A B].
 split;[now apply Z.eqb_eq|]. intros i I. apply forallb_forall with (x:=i) in B;[|apply in_seq;lia].
 unfold check in B. rewrite WbRobMask.cache_ok in B. unfold drives.
 destruct (row_at cells _ _) as [[j u [] [a|] y]|];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq in B. destruct B as [[-> ->] X]. now rewrite (StqFastTypeQIdCert.sound _ _ X).
Qed.
Lemma shape q : 0<=q<64 -> member (row_at cells) (m q O) 32.
Proof.
 intro Q. replace q with (Z.of_nat (Z.to_nat q)) by lia.
 assert (B:(Z.to_nat q<64)%nat) by lia. revert B. generalize (Z.to_nat q).
 intros i I. do 64 (destruct i;[vm_compute;auto|]);lia.
Qed.
End StqFastTypeQCutWires.
