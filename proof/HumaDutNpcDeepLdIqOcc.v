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
From Huma Require Import HumaDutStq HumaDutStqUpdate HumaDutStqWrite HumaDutRobDoneTally
 HumaDutNpcDeepPickCount HumaDutNpcDeepPickCompare HumaDutNpcDeepPickSelect HumaDutNpcDeepIqRoute HumaDutRobDoneOffers.
From Huma Require Import HumaDutNpcDeepBackLeast HumaDutNpcDeepLdIqOneHot HumaDutNpcDeepLdIqLayout HumaDutRobDoneExecute.
From Huma Require Import HumaDutNpcDeepLdIqStage.
From Huma Require Import HumaDutNpcDeepLdIqReady.
Module NpcDeepLdIqOcc.
Import ReadZero GprPermitFast WbRobMask NpcDeepLdIqReady NpcDeepLdIqStage.
Record row := Row {keep:link; kept:link; add:link; open_:link; pass:link; allow:link; accepted:link; reset:link}.
Definition ps:=[288;513;517;754;761;768;775]%nat.
Definition rows:=[
 Row (L 22965 513 790) (L 22966 517 882) (L 22967 754 98) (L 53168 288 67) (L 22968 761 9) (L 22969 768 308) (L 22970 775 241) (L 353934 775 1013);
 Row (L 23027 513 791) (L 23028 517 883) (L 23029 754 99) (L 53168 288 67) (L 23030 761 10) (L 23031 768 309) (L 23032 775 242) (L 353912 775 1014);
 Row (L 23088 513 792) (L 23089 517 884) (L 23090 754 100) (L 53168 288 67) (L 23091 761 11) (L 23092 768 310) (L 23093 775 243) (L 353680 775 1015);
 Row (L 23149 513 793) (L 23150 517 885) (L 23151 754 101) (L 53168 288 67) (L 23152 761 12) (L 23153 768 311) (L 23154 775 244) (L 353603 775 1016);
 Row (L 23209 513 794) (L 23210 517 886) (L 23211 754 102) (L 53168 288 67) (L 23212 761 13) (L 23213 768 312) (L 23214 775 245) (L 353514 775 1017);
 Row (L 23271 513 795) (L 23272 517 887) (L 23273 754 103) (L 53168 288 67) (L 23274 761 14) (L 23275 768 313) (L 23276 775 246) (L 353493 775 1018);
 Row (L 23332 513 796) (L 23333 517 888) (L 23334 754 104) (L 53168 288 67) (L 23335 761 15) (L 23336 768 314) (L 23337 775 247) (L 353482 775 1019);
 Row (L 23393 513 797) (L 23394 517 889) (L 23395 754 105) (L 53168 288 67) (L 23396 761 16) (L 23397 768 315) (L 23398 775 248) (L 353271 775 1020);
 Row (L 23453 513 798) (L 23454 517 890) (L 23455 754 106) (L 53168 288 67) (L 23456 761 17) (L 23457 768 316) (L 23458 775 249) (L 353218 775 1021);
 Row (L 23515 513 799) (L 23516 517 891) (L 23517 754 107) (L 53168 288 67) (L 23518 761 18) (L 23519 768 317) (L 23520 775 250) (L 353123 775 1022);
 Row (L 23576 513 800) (L 23577 517 892) (L 23578 754 108) (L 53168 288 67) (L 23579 761 19) (L 23580 768 318) (L 23581 775 251) (L 353088 775 1023);
 Row (L 23637 513 801) (L 23638 517 893) (L 23639 754 109) (L 53168 288 67) (L 23640 761 20) (L 23641 768 319) (L 23642 775 252) (L 353081 775 1024);
 Row (L 23697 513 802) (L 23698 517 894) (L 23699 754 110) (L 53168 288 67) (L 23700 761 21) (L 23701 768 320) (L 23702 775 253) (L 352896 775 1025);
 Row (L 23759 513 803) (L 23760 517 895) (L 23761 754 111) (L 53168 288 67) (L 23762 761 22) (L 23763 768 321) (L 23764 775 254) (L 352786 775 1026);
 Row (L 23820 513 804) (L 23821 517 896) (L 23822 754 112) (L 53168 288 67) (L 23823 761 23) (L 23824 768 322) (L 23825 775 255) (L 352710 775 1027);
 Row (L 23881 513 805) (L 23882 517 897) (L 23883 754 113) (L 53168 288 67) (L 23884 761 24) (L 23885 768 323) (L 23886 775 256) (L 352665 775 1028);
 Row (L 23941 513 806) (L 23942 517 898) (L 23943 754 114) (L 53168 288 67) (L 23944 761 25) (L 23945 768 324) (L 23946 775 257) (L 352657 775 1029);
 Row (L 24003 513 807) (L 24004 517 899) (L 24005 754 115) (L 53168 288 67) (L 24006 761 26) (L 24007 768 325) (L 24008 775 258) (L 352637 775 1030);
 Row (L 24066 513 808) (L 24067 517 900) (L 24068 754 116) (L 53168 288 67) (L 24069 761 27) (L 24070 768 326) (L 24071 775 259) (L 352423 775 1031);
 Row (L 24128 513 809) (L 24129 517 901) (L 24130 754 117) (L 53168 288 67) (L 24131 761 28) (L 24132 768 327) (L 24133 775 260) (L 352352 775 1032);
 Row (L 24191 513 810) (L 24192 517 902) (L 24193 754 118) (L 53168 288 67) (L 24195 761 29) (L 24196 768 328) (L 24197 775 261) (L 352260 775 1033);
 Row (L 24255 513 811) (L 24256 517 903) (L 24257 754 119) (L 53168 288 67) (L 24258 761 30) (L 24259 768 329) (L 24260 775 262) (L 352238 775 1034);
 Row (L 24317 513 812) (L 24318 517 904) (L 24319 754 120) (L 53168 288 67) (L 24320 761 31) (L 24321 768 330) (L 24322 775 263) (L 352225 775 1035);
 Row (L 24379 513 813) (L 24380 517 905) (L 24381 754 121) (L 53168 288 67) (L 24382 761 32) (L 24383 768 331) (L 24384 775 264) (L 351979 775 1036);
 Row (L 24442 513 814) (L 24443 517 906) (L 24444 754 122) (L 53168 288 67) (L 24445 761 33) (L 24446 768 332) (L 24447 775 265) (L 351922 775 1037);
 Row (L 24503 513 815) (L 24504 517 907) (L 24505 754 123) (L 53168 288 67) (L 24506 761 34) (L 24507 768 333) (L 24508 775 266) (L 351822 775 1038);
 Row (L 24563 513 816) (L 24564 517 908) (L 24565 754 124) (L 53168 288 67) (L 24566 761 35) (L 24567 768 334) (L 24568 775 267) (L 351785 775 1039);
 Row (L 24624 513 817) (L 24625 517 909) (L 24626 754 125) (L 53168 288 67) (L 24627 761 36) (L 24628 768 335) (L 24629 775 268) (L 351778 775 1040);
 Row (L 24685 513 818) (L 24686 517 910) (L 24687 754 126) (L 53168 288 67) (L 24688 761 37) (L 24689 768 336) (L 24690 775 269) (L 351587 775 1041);
 Row (L 24747 513 819) (L 24748 517 911) (L 24749 754 127) (L 53168 288 67) (L 24750 761 38) (L 24751 768 337) (L 24752 775 270) (L 351473 775 1042);
 Row (L 24808 513 820) (L 24809 517 912) (L 24810 754 128) (L 53168 288 67) (L 24811 761 39) (L 24812 768 338) (L 24813 775 271) (L 351390 775 1043);
 Row (L 24869 513 821) (L 24870 517 913) (L 24871 754 129) (L 53168 288 67) (L 24872 761 40) (L 24873 768 339) (L 24874 775 272) (L 351344 775 1044);
 Row (L 24929 513 822) (L 24930 517 914) (L 24931 754 130) (L 53168 288 67) (L 24932 761 41) (L 24933 768 340) (L 24934 775 273) (L 351332 775 1045);
 Row (L 24991 513 823) (L 24992 517 915) (L 24993 754 131) (L 53168 288 67) (L 24994 761 42) (L 24995 768 341) (L 24996 775 274) (L 351312 775 1046);
 Row (L 25053 513 824) (L 25054 517 916) (L 25055 754 132) (L 53168 288 67) (L 25056 761 43) (L 25057 768 342) (L 25058 775 275) (L 351077 775 1047);
 Row (L 25114 513 825) (L 25115 517 917) (L 25116 754 133) (L 53168 288 67) (L 25117 761 44) (L 25118 768 343) (L 25119 775 276) (L 351003 775 1048);
 Row (L 25174 513 826) (L 25175 517 918) (L 25176 754 134) (L 53168 288 67) (L 25177 761 45) (L 25178 768 344) (L 25179 775 277) (L 350912 775 1049);
 Row (L 25236 513 827) (L 25237 517 919) (L 25238 754 135) (L 53168 288 67) (L 25239 761 46) (L 25240 768 345) (L 25241 775 278) (L 350882 775 1050);
 Row (L 25297 513 828) (L 25298 517 920) (L 25299 754 136) (L 53168 288 67) (L 25300 761 47) (L 25301 768 346) (L 25302 775 279) (L 350869 775 1051);
 Row (L 25358 513 829) (L 25359 517 921) (L 25360 754 137) (L 53168 288 67) (L 25361 761 48) (L 25362 768 347) (L 25363 775 280) (L 350620 775 1052);
 Row (L 25419 513 830) (L 25420 517 922) (L 25421 754 138) (L 53168 288 67) (L 25422 761 49) (L 25423 768 348) (L 25424 775 281) (L 350566 775 1053);
 Row (L 25481 513 831) (L 25482 517 923) (L 25483 754 139) (L 53168 288 67) (L 25484 761 50) (L 25485 768 349) (L 25486 775 282) (L 350467 775 1054);
 Row (L 25541 513 832) (L 25542 517 924) (L 25543 754 140) (L 53168 288 67) (L 25544 761 51) (L 25545 768 350) (L 25546 775 283) (L 350430 775 1055);
 Row (L 25604 513 833) (L 25605 517 925) (L 25606 754 141) (L 53168 288 67) (L 25607 761 52) (L 25608 768 351) (L 25609 775 284) (L 350421 775 1056);
 Row (L 25667 513 834) (L 25668 517 926) (L 25669 754 142) (L 53168 288 67) (L 25670 761 53) (L 25671 768 352) (L 25672 775 285) (L 350235 775 1057);
 Row (L 25730 513 835) (L 25731 517 927) (L 25732 754 143) (L 53168 288 67) (L 25733 761 54) (L 25734 768 353) (L 25735 775 286) (L 350121 775 1058);
 Row (L 25792 513 836) (L 25793 517 928) (L 25794 754 144) (L 53168 288 67) (L 25796 761 55) (L 25797 768 354) (L 25798 775 287) (L 350037 775 1059);
 Row (L 25855 513 837) (L 25856 517 929) (L 25857 754 145) (L 53168 288 67) (L 25858 761 56) (L 25859 768 355) (L 25860 775 288) (L 349990 775 1060);
 Row (L 25918 513 838) (L 25919 517 930) (L 25920 754 146) (L 53168 288 67) (L 25921 761 57) (L 25922 768 356) (L 25923 775 289) (L 349979 775 1061);
 Row (L 25981 513 839) (L 25982 517 931) (L 25983 754 147) (L 53168 288 67) (L 25984 761 58) (L 25985 768 357) (L 25986 775 290) (L 349957 775 1062);
 Row (L 26042 513 840) (L 26043 517 932) (L 26044 754 148) (L 53168 288 67) (L 26045 761 59) (L 26046 768 358) (L 26047 775 291) (L 349714 775 1063);
 Row (L 26103 513 841) (L 26104 517 933) (L 26105 754 149) (L 53168 288 67) (L 26106 761 60) (L 26107 768 359) (L 26108 775 292) (L 349646 775 1064);
 Row (L 26164 513 842) (L 26165 517 934) (L 26166 754 150) (L 53168 288 67) (L 26167 761 61) (L 26168 768 360) (L 26169 775 293) (L 349563 775 1065);
 Row (L 26226 513 843) (L 26227 517 935) (L 26228 754 151) (L 53168 288 67) (L 26229 761 62) (L 26230 768 361) (L 26231 775 294) (L 349542 775 1066);
 Row (L 26286 513 844) (L 26287 517 936) (L 26288 754 152) (L 53168 288 67) (L 26289 761 63) (L 26290 768 362) (L 26291 775 295) (L 349530 775 1067);
 Row (L 26347 513 845) (L 26348 517 937) (L 26349 754 153) (L 53168 288 67) (L 26350 761 64) (L 26351 768 363) (L 26352 775 296) (L 349290 775 1068);
 Row (L 26407 513 846) (L 26408 517 938) (L 26409 754 154) (L 53168 288 67) (L 26410 761 65) (L 26411 768 364) (L 26412 775 297) (L 349234 775 1069);
 Row (L 26468 513 847) (L 26469 517 939) (L 26470 754 155) (L 53168 288 67) (L 26471 761 66) (L 26472 768 365) (L 26473 775 298) (L 349138 775 1070);
 Row (L 26528 513 848) (L 26529 517 940) (L 26530 754 156) (L 53168 288 67) (L 26531 761 67) (L 26532 768 366) (L 26533 775 299) (L 349099 775 1071);
 Row (L 26590 513 849) (L 26591 517 941) (L 26592 754 157) (L 53168 288 67) (L 26593 761 68) (L 26594 768 367) (L 26595 775 300) (L 349092 775 1072);
 Row (L 26651 513 850) (L 26652 517 942) (L 26653 754 158) (L 53168 288 67) (L 26654 761 69) (L 26655 768 368) (L 26656 775 301) (L 348931 775 1073);
 Row (L 26713 513 851) (L 26714 517 943) (L 26715 754 159) (L 53168 288 67) (L 26716 761 70) (L 26717 768 369) (L 26718 775 302) (L 348824 775 1074);
 Row (L 26773 513 852) (L 26774 517 944) (L 26775 754 160) (L 53168 288 67) (L 26776 761 71) (L 26777 768 370) (L 26778 775 303) (L 348744 775 1075);
 Row (L 26834 513 853) (L 26835 517 945) (L 26836 754 161) (L 53168 288 67) (L 26837 761 72) (L 26838 768 371) (L 26839 775 304) (L 348697 775 1076)].

Definition state i := nth i rows (Row z z z z z z z z).
Definition occ i:=valid (at_row i).
Definition enabled:=L 53168 288 67.
Definition wired (f:lookup_fn) l a b c :=
 match f (ReadZero.page l) (idx l) with
 | Some (RV.Eqn k w false None (VExprBinOp VBinBAnd (VExprCast n (VExprCond x y z)) m)) =>
    (k=?id l) && (w=?1) && same n (RV.num 1) && same m (RV.lit 1 (2^1-1)) &&
     same x a && same y b && same z c
 | _=>false end.
Lemma mux ps l a b c : wired (cache ps) l a b c=true ->
 drives l 1 (VExprCond a b c).
Proof.
 unfold wired,drives. rewrite cache_ok.
 destruct (row_at _ _ _) as [[k w [] [u|] e]|];try discriminate.
 destruct e;try discriminate. repeat match goal with
 | |- context [match ?x with _=>_ end] => is_var x;destruct x;try discriminate
 end.
 rewrite !andb_true_iff,!Z.eqb_eq. intros [[[[[[-> ->] A] B] C] D] E].
 now rewrite (same_ok _ _ A),(same_ok _ _ B),(same_ok _ _ C),(same_ok _ _ D),(same_ok _ _ E).
Qed.

Definition ff_b (f:lookup_fn) k l :=
 match f (ReadZero.page k) (idx k) with
 | Some (RV.Eqn j 1 true None e) => (j=?id k) && same e (RV.resize 1 (op l))
 | _=>false end.
Lemma save ps k l : ff_b (cache ps) k l=true -> saves k 1 l.
Proof.
 unfold ff_b,saves. rewrite cache_ok.
 destruct (row_at _ _ _) as [[j n c a e]|];try discriminate.
 destruct n as [|[p|p|]|];try discriminate. destruct c,a;try discriminate.
 rewrite andb_true_iff,Z.eqb_eq. intros [-> E]. now rewrite (same_ok _ _ E).
Qed.
Definition check f i:=let p:=state i in
 shape_b f (occ i) 1 && shape_b f (keep p) 1 &&
 drives_b f (kept p) 1 (la (op (occ i)) (op (keep p))) &&
 drives_b f (add p) 1 (VExprBinOp VBinLOr (op (kept p)) (op (we (cell i)))) &&
 shape_b f (allow p) 1 && drives_b f (pass p) 1 (la (op (add p)) (op enabled)) &&
 drives_b f (accepted p) 1 (la (op (pass p)) (op (allow p))) &&
 wired f (reset p) (node 2) (op (accepted p)) (RV.lit 1 0) &&
 ff_b f (occ i) (reset p).
Definition pages:=(851%nat::852%nat::288%nat::ps).
Lemma cert : let f:=cache pages in forallb (check f) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma ports i : (i<64)%nat -> let p:=state i in
 atwidth (occ i) 1 /\ atwidth (keep p) 1 /\
 drives (kept p) 1 (la (op (occ i)) (op (keep p))) /\
 drives (add p) 1 (VExprBinOp VBinLOr (op (kept p)) (op (we (cell i)))) /\
 atwidth (allow p) 1 /\ drives (pass p) 1 (la (op (add p)) (op enabled)) /\
 drives (accepted p) 1 (la (op (pass p)) (op (allow p))) /\
 drives (reset p) 1 (ReadZero.keep 1 (op (accepted p))) /\
 saves (occ i) 1 (reset p).
Proof.
 intro I. pose proof (proj1 (forallb_forall _ _) cert i (proj2 (in_seq 64 0 i) ltac:(lia))) as T.
 unfold check in T. rewrite !andb_true_iff in T. destruct T as ((((((((A&B)&C)&D)&E)&F)&G)&J)&K).
 refine (conj (GprPositiveMask.width _ _ _ A) (conj (GprPositiveMask.width _ _ _ B) _)).
 refine (conj (GprPositiveMask.extract _ _ _ _ C) (conj (GprPositiveMask.extract _ _ _ _ D) _)).
 refine (conj (GprPositiveMask.width _ _ _ E) (conj (GprPositiveMask.extract _ _ _ _ F) _)).
 exact (conj (GprPositiveMask.extract _ _ _ _ G) (conj (mux _ _ _ _ _ J) (save _ _ _ K))).
Qed.
End NpcDeepLdIqOcc.
