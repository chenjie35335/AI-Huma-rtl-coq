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
From Huma Require Import HumaDutGprPermitTree.
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchReplay HumaDutGprPermitEval
 HumaDutMatchPath HumaDutMatchMux HumaDutGprCommit HumaDutWb.
From Huma Require Import HumaDutGprPermitFlow HumaDutGprPermitPins HumaDutGprPermit
 HumaDutMatchRoutes HumaDutGprOriginLink HumaDutReclaim HumaDutArbKill HumaDutCsrIrq.
Import GprPermitTree GprPermitFast GprPermitEval.
From Huma Require Import HumaDutGprPositiveMask.
From Huma Require Import HumaDutGprPositivePins.
From Huma Require Import HumaDutGprPositiveBit.
From Huma Require Import HumaDutGprPositiveOp.
From Huma Require Import HumaDutGprPositiveFields.
From Huma Require Import HumaDutGprPositiveFlow HumaDutStqFastTypeFault.
From Huma Require Import HumaDutGprPositiveReplay HumaDutGprAddr HumaDutRdPlan HumaDutRdLookup
 HumaDutRdDecode HumaDutNoWrite HumaDutUpper HumaDutResultRd HumaDutLoadDecode HumaDutUValue.
From Huma Require Import HumaDutGprPositiveLookup HumaDutGprOriginCommit HumaDutFetchLine
 HumaDutExLoadReplay HumaDutChecker HumaDutCapture0.
From Huma Require Import HumaDutGprPositiveAddress HumaDutStqFastTypePf HumaDutCsrEvent HumaDutGprSplit
 HumaDutGprData HumaDutGprTrace HumaDutRobMask.
From Huma Require Import HumaDutGprPositive HumaDutStqFastTypeRetire HumaDutLdEnable
 HumaDutLdStep HumaDutRdStep HumaDutExDivRoute HumaDutWbRobExplain HumaDutWbRobExecution
 HumaDutWbRobTransition HumaDutWbRobLoadFire HumaDutWbRobFall HumaDutWbRobNonzero
 HumaDutWbRobExclusive HumaDutWbRobPacket HumaDutWbRobCommit HumaDutWbRob
 HumaDutArbIssue HumaDutArbExec HumaDutArbInteger HumaDutArbProducer HumaDutArbKill.
From Huma Require Import HumaDutStq HumaDutStqUpdate HumaDutStqWrite HumaDutRobDoneTally HumaDutRobDoneOffers HumaDutRobDoneSend HumaDutRobDoneHead.
From Huma Require Import HumaDutGprIqCount HumaDutGprIqCompare HumaDutGprIqSelect HumaDutGprOpIqRoute
 HumaDutGprIqOneHot HumaDutGprIqHistory HumaDutGprIqLayout HumaDutGprIqStage HumaDutGprIqOrder
 HumaDutGprIqExclusive HumaDutGprIqActive HumaDutGprIqRequest HumaDutGprIqDispatch HumaDutGprIqGrant.
Module CsrPathRowReady.
Import ReadZero.
Record row := Row {valid:link; c0:link; r0:link; c1:link; r1:link; c2:link; ready:link}.
Definition ps:=[103;107;114;117;849;850;851]%nat.
Definition rows:=[
Row (L 237028 849 1056) (L 17314 103 176) (L 17316 107 403) (L 17317 103 177) (L 17318 114 79) (L 17319 103 178) (L 17320 117 698);
Row (L 237391 849 1419) (L 17388 103 179) (L 17389 107 404) (L 17390 103 180) (L 17391 114 80) (L 17392 103 181) (L 17393 117 699);
Row (L 237754 850 328) (L 17463 103 182) (L 17464 107 405) (L 17465 103 183) (L 17466 114 81) (L 17467 103 184) (L 17468 117 700);
Row (L 238117 850 691) (L 17537 103 185) (L 17538 107 406) (L 17539 103 186) (L 17540 114 82) (L 17541 103 187) (L 17542 117 701);
Row (L 238480 850 1054) (L 17611 103 188) (L 17612 107 407) (L 17613 103 189) (L 17614 114 83) (L 17615 103 190) (L 17616 117 702);
Row (L 238843 850 1417) (L 17684 103 191) (L 17686 107 408) (L 17687 103 192) (L 17688 114 84) (L 17689 103 193) (L 17690 117 703);
Row (L 239008 851 97) (L 17759 103 194) (L 17760 107 409) (L 17761 103 195) (L 17762 114 85) (L 17763 103 196) (L 17764 117 704);
Row (L 239041 851 130) (L 17834 103 197) (L 17835 107 410) (L 17836 103 198) (L 17837 114 86) (L 17838 103 199) (L 17839 117 705);
Row (L 239074 851 163) (L 17907 103 200) (L 17908 107 411) (L 17909 103 201) (L 17910 114 87) (L 17911 103 202) (L 17912 117 706);
Row (L 239107 851 196) (L 17982 103 203) (L 17983 107 412) (L 17984 103 204) (L 17985 114 88) (L 17986 103 205) (L 17987 117 707);
Row (L 237061 849 1089) (L 18056 103 206) (L 18058 107 413) (L 18059 103 207) (L 18060 114 89) (L 18061 103 208) (L 18062 117 708);
Row (L 237094 849 1122) (L 18130 103 209) (L 18131 107 414) (L 18132 103 210) (L 18133 114 90) (L 18134 103 211) (L 18135 117 709);
Row (L 237127 849 1155) (L 18204 103 212) (L 18205 107 415) (L 18206 103 213) (L 18207 114 91) (L 18208 103 214) (L 18209 117 710);
Row (L 237160 849 1188) (L 18277 103 215) (L 18278 107 416) (L 18279 103 216) (L 18280 114 92) (L 18281 103 217) (L 18282 117 711);
Row (L 237193 849 1221) (L 18351 103 218) (L 18352 107 417) (L 18353 103 219) (L 18354 114 93) (L 18355 103 220) (L 18356 117 712);
Row (L 237226 849 1254) (L 18424 103 221) (L 18426 107 418) (L 18427 103 222) (L 18428 114 94) (L 18429 103 223) (L 18430 117 713);
Row (L 237259 849 1287) (L 18498 103 224) (L 18499 107 419) (L 18500 103 225) (L 18501 114 95) (L 18502 103 226) (L 18503 117 714);
Row (L 237292 849 1320) (L 18573 103 227) (L 18574 107 420) (L 18575 103 228) (L 18576 114 96) (L 18577 103 229) (L 18578 117 715);
Row (L 237325 849 1353) (L 18647 103 230) (L 18648 107 421) (L 18649 103 231) (L 18650 114 97) (L 18651 103 232) (L 18652 117 716);
Row (L 237358 849 1386) (L 18722 103 233) (L 18723 107 422) (L 18724 103 234) (L 18725 114 98) (L 18726 103 235) (L 18727 117 717);
Row (L 237424 849 1452) (L 18795 103 236) (L 18797 107 423) (L 18798 103 237) (L 18799 114 99) (L 18800 103 238) (L 18801 117 718);
Row (L 237457 850 31) (L 18869 103 239) (L 18870 107 424) (L 18871 103 240) (L 18874 114 100) (L 18875 103 241) (L 18876 117 719);
Row (L 237490 850 64) (L 18947 103 242) (L 18948 107 425) (L 18949 103 243) (L 18950 114 101) (L 18951 103 244) (L 18953 117 720);
Row (L 237523 850 97) (L 19023 103 245) (L 19024 107 426) (L 19025 103 246) (L 19026 114 102) (L 19027 103 247) (L 19028 117 721);
Row (L 237556 850 130) (L 19098 103 248) (L 19099 107 427) (L 19100 103 249) (L 19101 114 103) (L 19102 103 250) (L 19103 117 722);
Row (L 237589 850 163) (L 19174 103 251) (L 19176 107 428) (L 19177 103 252) (L 19178 114 104) (L 19179 103 253) (L 19180 117 723);
Row (L 237622 850 196) (L 19251 103 254) (L 19252 107 429) (L 19253 103 255) (L 19254 114 105) (L 19255 103 256) (L 19256 117 724);
Row (L 237655 850 229) (L 19326 103 257) (L 19327 107 430) (L 19328 103 258) (L 19329 114 106) (L 19330 103 259) (L 19332 117 725);
Row (L 237688 850 262) (L 19400 103 260) (L 19401 107 431) (L 19402 103 261) (L 19403 114 107) (L 19404 103 262) (L 19405 117 726);
Row (L 237721 850 295) (L 19476 103 263) (L 19477 107 432) (L 19478 103 264) (L 19479 114 108) (L 19480 103 265) (L 19481 117 727);
Row (L 237787 850 361) (L 19551 103 266) (L 19552 107 433) (L 19553 103 267) (L 19554 114 109) (L 19555 103 268) (L 19556 117 728);
Row (L 237820 850 394) (L 19624 103 269) (L 19625 107 434) (L 19626 103 270) (L 19628 114 110) (L 19629 103 271) (L 19630 117 729);
Row (L 237853 850 427) (L 19698 103 272) (L 19699 107 435) (L 19700 103 273) (L 19701 114 111) (L 19702 103 274) (L 19703 117 730);
Row (L 237886 850 460) (L 19773 103 275) (L 19774 107 436) (L 19775 103 276) (L 19776 114 112) (L 19777 103 277) (L 19778 117 731);
Row (L 237919 850 493) (L 19847 103 278) (L 19848 107 437) (L 19849 103 279) (L 19850 114 113) (L 19851 103 280) (L 19852 117 732);
Row (L 237952 850 526) (L 19921 103 281) (L 19922 107 438) (L 19923 103 282) (L 19924 114 114) (L 19925 103 283) (L 19926 117 733);
Row (L 237985 850 559) (L 19995 103 284) (L 19996 107 439) (L 19997 103 285) (L 19999 114 115) (L 20000 103 286) (L 20001 117 734);
Row (L 238018 850 592) (L 20070 103 287) (L 20071 107 440) (L 20072 103 288) (L 20073 114 116) (L 20074 103 289) (L 20075 117 735);
Row (L 238051 850 625) (L 20144 103 290) (L 20145 107 441) (L 20146 103 291) (L 20147 114 117) (L 20148 103 292) (L 20149 117 736);
Row (L 238084 850 658) (L 20217 103 293) (L 20218 107 442) (L 20219 103 294) (L 20220 114 118) (L 20221 103 295) (L 20222 117 737);
Row (L 238150 850 724) (L 20293 103 296) (L 20294 107 443) (L 20295 103 297) (L 20296 114 119) (L 20297 103 298) (L 20298 117 738);
Row (L 238183 850 757) (L 20367 103 299) (L 20368 107 444) (L 20369 103 300) (L 20371 114 120) (L 20372 103 301) (L 20373 117 739);
Row (L 238216 850 790) (L 20441 103 302) (L 20442 107 445) (L 20443 103 303) (L 20444 114 121) (L 20445 103 304) (L 20446 117 740);
Row (L 238249 850 823) (L 20515 103 305) (L 20516 107 446) (L 20517 103 306) (L 20518 114 122) (L 20519 103 307) (L 20520 117 741);
Row (L 238282 850 856) (L 20588 103 308) (L 20589 107 447) (L 20590 103 309) (L 20591 114 123) (L 20592 103 310) (L 20593 117 742);
Row (L 238315 850 889) (L 20662 103 311) (L 20663 107 448) (L 20664 103 312) (L 20665 114 124) (L 20666 103 313) (L 20667 117 743);
Row (L 238348 850 922) (L 20735 103 314) (L 20736 107 449) (L 20737 103 315) (L 20739 114 125) (L 20740 103 316) (L 20741 117 744);
Row (L 238381 850 955) (L 20810 103 317) (L 20811 107 450) (L 20812 103 318) (L 20813 114 126) (L 20814 103 319) (L 20815 117 745);
Row (L 238414 850 988) (L 20885 103 320) (L 20886 107 451) (L 20887 103 321) (L 20888 114 127) (L 20889 103 322) (L 20890 117 746);
Row (L 238447 850 1021) (L 20962 103 323) (L 20963 107 452) (L 20964 103 324) (L 20965 114 128) (L 20966 103 325) (L 20967 117 747);
Row (L 238513 850 1087) (L 21037 103 326) (L 21039 107 453) (L 21040 103 327) (L 21041 114 129) (L 21042 103 328) (L 21043 117 748);
Row (L 238546 850 1120) (L 21113 103 329) (L 21114 107 454) (L 21115 103 330) (L 21116 114 130) (L 21117 103 331) (L 21118 117 749);
Row (L 238579 850 1153) (L 21189 103 332) (L 21190 107 455) (L 21191 103 333) (L 21192 114 131) (L 21193 103 334) (L 21195 117 750);
Row (L 238612 850 1186) (L 21266 103 335) (L 21267 107 456) (L 21268 103 336) (L 21269 114 132) (L 21270 103 337) (L 21271 117 751);
Row (L 238645 850 1219) (L 21341 103 338) (L 21342 107 457) (L 21343 103 339) (L 21344 114 133) (L 21345 103 340) (L 21346 117 752);
Row (L 238678 850 1252) (L 21416 103 341) (L 21417 107 458) (L 21418 103 342) (L 21419 114 134) (L 21420 103 343) (L 21421 117 753);
Row (L 238711 850 1285) (L 21490 103 344) (L 21491 107 459) (L 21492 103 345) (L 21494 114 135) (L 21495 103 346) (L 21496 117 754);
Row (L 238744 850 1318) (L 21565 103 347) (L 21566 107 460) (L 21567 103 348) (L 21568 114 136) (L 21569 103 349) (L 21570 117 755);
Row (L 238777 850 1351) (L 21639 103 350) (L 21640 107 461) (L 21641 103 351) (L 21642 114 137) (L 21643 103 352) (L 21644 117 756);
Row (L 238810 850 1384) (L 21714 103 353) (L 21715 107 462) (L 21716 103 354) (L 21717 114 138) (L 21718 103 355) (L 21719 117 757);
Row (L 238876 850 1450) (L 21789 103 356) (L 21790 107 463) (L 21791 103 357) (L 21792 114 139) (L 21793 103 358) (L 21794 117 758);
Row (L 238909 850 1483) (L 21862 103 359) (L 21863 107 464) (L 21864 103 360) (L 21866 114 140) (L 21867 103 361) (L 21868 117 759);
Row (L 238942 851 31) (L 21936 103 362) (L 21937 107 465) (L 21938 103 363) (L 21939 114 141) (L 21940 103 364) (L 21941 117 760);
Row (L 238975 851 64) (L 22011 103 365) (L 22012 107 466) (L 22013 103 366) (L 22014 114 142) (L 22015 103 367) (L 22016 117 761)].
Definition z:=L 0 0 0.
Definition at_row i := nth i rows (Row z z z z z z z).
Definition stage f a b c:=shape_b f b 1 && drives_b f c 1 (la (op a) (op b)).
Definition check f p:= shape_b f (valid p) 1 &&
 stage f (valid p) (c0 p) (r0 p) && stage f (r0 p) (c1 p) (r1 p) && stage f (r1 p) (c2 p) (ready p).
Lemma cert : let f:=WbRobMask.cache ps in forallb (check f) rows=true.
Proof. vm_compute;reflexivity. Qed.
Definition live st i:=flag st (id (valid (at_row i))).
Theorem eligible d st i : observed d st -> (i<64)%nat ->
 flag st (id (ready (at_row i)))=true -> live st i=true.
Proof.
 intros H I. pose proof (proj1 (forallb_forall _ _) cert _ (@nth_In _ i rows (Row z z z z z z z) I)) as T.
 change (check (WbRobMask.cache ps) (at_row i)=true) in T.
 unfold check,stage in T. rewrite !andb_true_iff in T. destruct T as (((V & [C0 R0]) & [C1 R1]) & [C2 R2]).
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ (GprPositiveMask.extract _ _ _ _ R0)
   (tap_bit _ _ H _ _ _ (GprPositiveMask.width _ _ _ V))
   (tap_bit _ _ H _ _ _ (GprPositiveMask.width _ _ _ C0))) as A.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ (GprPositiveMask.extract _ _ _ _ R1) A
   (tap_bit _ _ H _ _ _ (GprPositiveMask.width _ _ _ C1))) as B.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ (GprPositiveMask.extract _ _ _ _ R2) B
   (tap_bit _ _ H _ _ _ (GprPositiveMask.width _ _ _ C2))) as C.
 rewrite (ReadRoute.bit_value _ _ _ _ C),!andb_true_iff. intros [[[U _] _] _]. exact U.
Qed.
End CsrPathRowReady.
