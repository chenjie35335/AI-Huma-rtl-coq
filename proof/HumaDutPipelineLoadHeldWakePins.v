From Huma Require Import HumaDutCsrPathIqLoadResult HumaDutNpcDeepLdIqLsuClean HumaDutNpcDeepLdIqLsuBack.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots.
Import Frame Bus.
From Huma Require Import HumaDutPriority HumaDutEdge.

From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutStqFastTypeQNoA.

From Huma Require Import HumaDutPipelineLoadReport HumaDutStqFastTypeStore HumaDutIrqWinner.

From Huma Require Import HumaDutPipelineLoadPayload.
From Huma Require Import HumaDutStqDataVersion HumaDutAddMove.
From Huma Require Import HumaDutExLoadAgHistory HumaDutExLoadAgIssue HumaDutExLoadLast
 HumaDutExLoadRetire HumaDutPipelineLoadEffective HumaDutPipelineLoadPaHistory HumaDutWbRobRetained.
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutLdOwnerRead.

From Huma Require Import HumaDutPipelineLoadPaRoute HumaDutPipelineLoadAgOwner
 HumaDutPipelineLoadAgSent HumaDutPipelineLoadAgLatch HumaDutPipelineLoadAgStay HumaDutCsrPathFlow
 HumaDutRobDonePhysical HumaDutRobDonePort HumaDutGprOriginLink HumaDutGprLastOp
 HumaDutStqFastTypeRetire HumaDutWbRobNonzero HumaDutGprPositive HumaDutWbRobOrdinary
 HumaDutOrdinaryEntry HumaDutStqWrite.
From Huma Require Import HumaDutPipelineLoadPrfMux HumaDutPipelineLoadRsIndex
 HumaDutPipelineOperandGrant HumaDutPipelineRegisterVersion HumaDutPipelineLoadAgRoute
 HumaDutPipelineLoadChecker HumaDutFrontTranslation HumaDutPipelineLoadChosen HumaDutChecker.
From Huma Require Import HumaDutPipelineLoadOperand HumaDutPipelineLoadPaCertain
 HumaDutPipelineLoadAgReady HumaDutNpcDeepLdIqLsuFault.
From Huma Require Import HumaDutPipelineLoadBusyLaunch HumaDutNpcDeepStaTlbBusyEffective
 HumaDutPipelineStoreBoth HumaDutPipelineLoadAgDecode HumaDutCsrPathIqRs1 HumaDutPc.
From Huma Require Import HumaDutPipelineLoadReturned HumaDutPipelineLoadPf HumaDutPipelineDelivery
 HumaDutPipelineStoreWindow HumaDutStqStaMode HumaDutNpcDeepStaTlbStable.
From Huma Require Import HumaDutPipelineLoadWrite HumaDutCsrEvent.
From Huma Require Import HumaDutPipelineLoadWindow HumaDutPipelineLoadPfFinal.
From Huma Require Import HumaDutPipelineLoadRetired HumaDutPipelineLoadWord HumaDutExLoadAgFinal
 HumaDutExLoadAgUpdate HumaDutPipelineLoadPaVa HumaDutExLoadReplay.
From Huma Require Import HumaDutPipelineLoadMatch HumaDutPipelineLoadReply HumaDutPipelineLoadConsensus.
From Huma Require Import HumaDutPipelineLoadBus HumaDutPipelineLoadReplay HumaDutPipelineLoadIssued
 HumaDutNpcDeepLdKeep HumaDutNpcDeepLdWindow HumaDutNpcDeepLdIssue HumaDutNpcDeepLdDistinct
 HumaDutNpcDeepTagUnited HumaDutFrontRetired HumaDutCsrPathIqLoadPending HumaDutPipelineLoadEqual
 HumaDutPipelineLoadSaved HumaDutPipelineLoadDevicePort HumaDutPipelineLoadDevice HumaDutPipelineLoadForward
 HumaDutPipelineLoadWordMux HumaDutPipelineLoadRealign HumaDutPipelineLoadExtract HumaDutExLoadTree HumaDutExLoadMux HumaDutPc
 HumaDutNpcDeepLdIqLsuResult HumaDutNpcDeepLdIqLsuMux.
From Huma Require Import HumaDutPipelineLoadFormat HumaDutPipelineLoadWordPins HumaDutReadZero.
From Huma Require Import HumaDutPipelineLoadHazard HumaDutPipelineStoreResidency
 HumaDutPipelineLoadPhysicalData HumaDutPipelineStoreReport HumaDutStqProtocol.
From Huma Require Import HumaDutPipelineStoreChecker HumaDutPipelineSv32Load HumaDutPipelineFetchReport
 HumaDutPipelineWalk HumaDutPipelineDirect HumaDutPtwNextLineRecords HumaDutFaultData
 HumaDutKnownMismatch HumaDutCsrPathExact HumaDutPipelineLoadGuarded HumaDutPipelineLoadWordMux.
From Huma Require Import HumaDutPipelineMemoryChecker HumaDutPipelineEpochScan.
From Huma Require Import HumaDutPipelinePulseCheck HumaDutPipelinePulseRetire HumaDutPipelineWakeFind
 HumaDutPipelineEpochService HumaDutPipelineLoadEqual HumaDutStqFastTypeQBPayload
 HumaDutStqFastTypeQBPayloadAge HumaDutPipelineStoreBoth HumaDutPipelineLoadWindow.
From Huma Require Import HumaDutPipelineLoadWrite.
From Huma Require Import HumaDutPipelinePulseEvidence HumaDutPipelineLoadPfFinal
 HumaDutWbRobNonzero.
From Huma Require Import HumaDutPipelinePulseFinal.
From Huma Require Import HumaDutPipelinePulseLoad HumaDutPrf HumaDutWbRobCommit HumaDutPipelineLoadHeld HumaDutStateNextProducer HumaDutNpcDeepLdIqLsuStable HumaDutArbReplay HumaDutArbResults HumaDutStqFastHistory.
From Huma Require Import HumaDutPipelineLoadNormal.
From Huma Require Import HumaDutPipelineTranslated HumaDutPipelineRetirement HumaDutPipelineConsumer HumaDutPipelineSv32Load HumaDutStqFastTypeStore.
From Huma Require Import HumaDutPipelineLoadNormalSingle HumaDutPipelinePeripheral.
From Huma Require Import HumaDutPipelineLoadBoundary HumaDutPipelineLoadFlushReply
 HumaDutPipelineLoadFlushData HumaDutPipelineLoadFieldMapped HumaDutCsrIrq HumaDutLdEnable.
From Huma Require Import HumaDutPipelineLoadOffsetHit HumaDutPipelineLoadField HumaDutPipelineLoadMatch
 HumaDutPipelineLoadNormalCache HumaDutPipelineLoadPaHistory HumaDutPipelineLoadPaStep
 HumaDutPipelineLoadOffsetData HumaDutPipelineStorePhysical HumaDutPipelineLoadFieldReference
 HumaDutPipelineLoadEffective HumaDutExLoadAgFinal HumaDutExLoadAgHistory HumaDutLdOwnerHistory
 HumaDutExLoadFields HumaDutExLoadResolve HumaDutPipelineLoadExact HumaDutPipelineLoadFlushValue
 HumaDutPipelineLoadNormal HumaDutLdOwnerRead HumaDutExLoadAgUpdate HumaDutPipelineLoadPaSelect
 HumaDutPipelineLoadDevice HumaDutPipelineLoadRealign HumaDutPipelineLoadExtract HumaDutPipelineLoadReply
 HumaDutPipelineLoadWordBank HumaDutLoadAddress HumaDutEdge HumaDutBus.
From Huma Require Import HumaDutPipelineLoadDeliveryExact HumaDutPipelineFiltered.
From Huma Require Import HumaDutPipelineDeviceOffsets.
From Huma Require Import HumaDutPipelineAccess HumaDutPipelineDataEffective HumaDutPipelineWalkRequest
 HumaDutPipelineIrqAdmits HumaDutIrqExact.
From Huma Require Import HumaDutPipelineLoadPaActual HumaDutPipelineLoadField.
From Huma Require Import HumaDutPipelineLoadNormal.
From Huma Require Import HumaDutPipelineLoadSelect HumaDutPipelineLoadDirect
 HumaDutPipelineLoadNoTake HumaDutPipelineLoadNoTakeCache HumaDutNpcDeepLdIqLsuPriority.
From Huma Require Import HumaDutPipelineLoadBits.
From Huma Require Import HumaDutPipelineLoadNormalPort HumaDutPipelineLoadMatch.
From Huma Require Import HumaDutPipelineLoadPaSource HumaDutPipelineL1Unique
 HumaDutPipelineLoadPaWire HumaDutPipelineAgState HumaDutPipelineRpUnique
 HumaDutNpcDeepLdIqRpResident HumaDutNpcDeepLdIqRpLive HumaDutNpcDeepLdKeep.
From Huma Require Import HumaDutPipelineLoadLaunchSet HumaDutNpcDeepLdIqLsuHasData HumaDutExLoadQueue.
From Huma Require Import HumaDutPipelineEpochWinner HumaDutPipelineWriteRows HumaDutPipelineWriteDcl.
From Huma Require Import HumaDutPipelineLoadFlushIssued HumaDutNpcDeepLdWindow
 HumaDutPipelineLoadPending HumaDutPipelineLoadUnique HumaDutPipelineLoadEqual.
From Huma Require Import HumaDutPipelineLoadRawPins HumaDutPipelineWriteLaunch HumaDutPipelineWriteDuplicate.
From Huma Require Import HumaDutPipelineLoadTake HumaDutPipelineLoadShifted
 HumaDutPipelineLoadExpand HumaDutPipelineLoadExpandPins HumaDutCapture HumaDutExLoadMux
 HumaDutExLoadResponse HumaDutPc HumaDutPipelineLoadExtend HumaDutLoadCore HumaDutPipelineLoadWbd
 HumaDutPipelineLoadRawBypass HumaDutPipelineLoadFallback HumaDutNpcBankCheck HumaDutPipelineLoadErase.
From Huma Require Import HumaDutResultCheck HumaDutStore HumaDutPipelineLoadWordBank HumaNative.
From Huma Require Import HumaDutPipelineLoadSample HumaDutPipelineLoadNoTake.
Import Bus ReadZero LoadLogic NpcBankCheck.
From Huma Require Import HumaDutPipelineLoadNoTakePort HumaDutPipelineLoadNoTakeWake
 HumaDutPipelineLoadDeviceSeen HumaDutPipelineLoadChannel HumaDutPipelineLoadEntry HumaDutPipelineLoadEntryPf
 HumaDutNpcDeepLdIqLsuDataGate HumaDutNpcDeepLdIqLsuResult HumaDutNpcDeepLdIqLsuCapture
 HumaDutNpcDeepLdIqLsuBank HumaDutNpcDeepLdIqLsuWbp HumaDutNpcDeepLdIqLsuFault
 HumaDutNpcDeepLdGate HumaDutNpcDeepLdWires HumaDutNpcDeepLdEval HumaDutNpcDeepLdAg
 HumaDutNpcDeepLdState HumaDutPipelineLoadGroup HumaDutNpcDeepLdFlush.
From Huma Require Import HumaDutPipelineLoadHeldStep HumaDutExLoadAgPins HumaDutStq HumaDutLdOwnerUpdate
 HumaDutNpcDeepLdResponse HumaDutPipelineLoadAgReady HumaDutPipelineLoadDeviceSeen HumaDutNpcDeepLdFree.
From Huma Require Import HumaDutPipelineLoadHeldWindow HumaDutNpcDeepLdIqLsuDataPins HumaDutPipelineWriteParkPins
 HumaDutPipelineLoadFwdMux HumaDutRobFlags HumaDutReadRoute.
From Huma Require Import HumaDutPipelineLoadHeldCapture HumaDutPipelineLoadHeldDecode
 HumaDutNpcDeepLdArrival HumaDutNpcDeepLdArmed HumaDutNpcDeepLdIqLsuSpan.
From Huma Require Import HumaDutPipelineLoadHeldMeta HumaDutNpcDeepLdEligible HumaDutPipelineWriteDc.
From Huma Require Import HumaDutPipelineLoadHeldMux.
From Huma Require Import HumaDutPipelineLoadHeldReport HumaDutPipelineLoadHeldIdle.
From Huma Require Import HumaDutPipelineLoadHeldExact HumaDutPipelineLoadWakeSet HumaDutPipelineLoadWakeSetPins
 HumaDutPipelineLoadWakeCapture HumaDutPipelineLoadWakeCtrl HumaDutPipelineLoadWakeGo HumaDutPipelineLoadWakePins
 HumaDutPipelineLoadWakePmux HumaDutPipelineLoadWakePack HumaDutPipelineLoadWakeIdle HumaDutReclaim.
Module PipelineLoadHeldWakePins.
Import NpcDeepLdIqLsuDataPins PipelineLoadRawBypass.
Record route:=R {selected:link; cause:link; hold:link; mid:link; inner:link; u1:link; u2:link; placed:link; raw:link; u0:link}.
Definition rows:=[
R (L 358461 836 151) (L 358448 577 126) (L 358436 835 626) (L 358435 835 198) (L 358434 834 493) (L 394182 14 9) (L 394181 14 8) (L 175088 816 908) (L 175087 816 743) (L 394198 14 25);
R (L 358021 836 145) (L 358028 577 119) (L 357998 835 620) (L 357997 835 192) (L 357996 834 488) (L 393994 13 2129) (L 393993 13 2128) (L 175115 816 907) (L 175114 816 742) (L 394010 13 2145);
R (L 357612 836 139) (L 357619 577 112) (L 357589 835 614) (L 357588 835 186) (L 357587 834 483) (L 393812 13 1947) (L 393811 13 1946) (L 175145 816 906) (L 175144 816 741) (L 393828 13 1963);
R (L 357176 836 133) (L 357183 577 105) (L 357153 835 608) (L 357152 835 180) (L 357151 834 478) (L 393611 13 1746) (L 393610 13 1745) (L 175171 816 905) (L 175170 816 740) (L 393627 13 1762);
R (L 356765 836 127) (L 356773 577 98) (L 356740 835 602) (L 356738 835 174) (L 356737 834 473) (L 393424 13 1559) (L 393423 13 1558) (L 175199 816 903) (L 175198 816 738) (L 393443 13 1578);
R (L 356315 836 121) (L 356324 577 91) (L 356289 835 596) (L 356288 835 168) (L 356287 834 468) (L 393206 13 1341) (L 393205 13 1340) (L 175226 816 902) (L 175225 816 737) (L 393224 13 1359);
R (L 355860 836 115) (L 355868 577 84) (L 355836 835 590) (L 355835 835 162) (L 355834 834 463) (L 393001 13 1136) (L 393000 13 1135) (L 175254 816 901) (L 175253 816 736) (L 393018 13 1153);
R (L 355417 836 109) (L 355424 577 77) (L 355392 835 584) (L 355391 835 156) (L 355390 834 458) (L 392808 13 943) (L 392807 13 942) (L 175283 816 900) (L 175282 816 735) (L 392824 13 959);
R (L 354963 836 103) (L 354970 577 70) (L 354936 835 578) (L 354935 835 150) (L 354934 834 453) (L 392608 13 743) (L 392607 13 742) (L 175312 816 899) (L 175311 816 734) (L 392626 13 761);
R (L 354507 836 97) (L 354515 577 63) (L 354482 835 572) (L 354481 835 144) (L 354480 834 448) (L 392429 13 564) (L 392428 13 563) (L 175340 816 898) (L 175339 816 733) (L 392445 13 580);
R (L 354076 836 85) (L 354083 577 49) (L 354053 835 560) (L 354052 835 132) (L 354051 834 438) (L 392246 13 381) (L 392245 13 380) (L 175366 816 897) (L 175365 816 732) (L 392262 13 397);
R (L 353655 836 79) (L 353663 577 42) (L 353630 835 554) (L 353629 835 126) (L 353627 834 433) (L 392059 13 194) (L 392058 13 193) (L 175395 817 23) (L 175394 816 795) (L 392076 13 211);
R (L 353247 836 73) (L 353254 577 35) (L 353223 835 548) (L 353222 835 120) (L 353221 834 428) (L 391880 13 15) (L 391879 13 14) (L 175422 817 22) (L 175421 816 794) (L 391897 13 32);
R (L 352812 836 67) (L 352820 577 28) (L 352789 835 542) (L 352788 835 114) (L 352787 834 423) (L 391680 12 2122) (L 391679 12 2121) (L 175450 817 21) (L 175449 816 793) (L 391696 12 2138);
R (L 352400 836 61) (L 352407 577 21) (L 352377 835 536) (L 352376 835 108) (L 352375 834 418) (L 391500 12 1942) (L 391499 12 1941) (L 175478 817 19) (L 175477 816 791) (L 391516 12 1958);
R (L 351952 836 55) (L 351960 577 14) (L 351926 835 530) (L 351925 835 102) (L 351924 834 413) (L 391284 12 1726) (L 391283 12 1725) (L 175506 817 18) (L 175505 816 790) (L 391303 12 1745);
R (L 351500 836 49) (L 351507 577 7) (L 351476 835 524) (L 351475 835 96) (L 351474 834 408) (L 391079 12 1521) (L 391078 12 1520) (L 175533 816 904) (L 175532 816 739) (L 391096 12 1538);
R (L 351053 836 43) (L 351061 577 0) (L 351028 835 518) (L 351027 835 90) (L 351026 834 403) (L 390885 12 1327) (L 390884 12 1326) (L 175561 817 20) (L 175560 816 792) (L 390902 12 1344);
R (L 350595 836 37) (L 350602 576 1066) (L 350570 835 512) (L 350569 835 84) (L 350568 834 398) (L 390685 12 1127) (L 390684 12 1126) (L 175589 817 17) (L 175588 816 789) (L 390702 12 1144);
R (L 350149 836 31) (L 350157 576 1059) (L 350124 835 506) (L 350123 835 78) (L 350122 834 393) (L 390508 12 950) (L 390507 12 949) (L 175621 817 16) (L 175619 816 788) (L 390524 12 966);
R (L 349691 836 19) (L 349698 576 1045) (L 349668 835 494) (L 349667 835 66) (L 349666 834 383) (L 390327 12 769) (L 390326 12 768) (L 175650 817 15) (L 175649 816 787) (L 390343 12 785);
R (L 349264 836 13) (L 349272 576 1038) (L 349239 835 488) (L 349238 835 60) (L 349237 834 378) (L 390145 12 587) (L 390144 12 586) (L 175677 817 14) (L 175676 816 786) (L 390162 12 604);
R (L 348851 836 7) (L 348858 576 1031) (L 348827 835 482) (L 348826 835 54) (L 348825 834 373) (L 389961 12 403) (L 389960 12 402) (L 175704 817 13) (L 175703 816 785) (L 389977 12 419);
R (L 348429 836 1) (L 348437 576 1024) (L 348406 835 476) (L 348405 835 48) (L 348404 834 368) (L 389761 12 203) (L 389760 12 202) (L 175731 817 12) (L 175730 816 784) (L 389777 12 219);
R (L 348038 835 907) (L 348046 576 1017) (L 348012 835 470) (L 348011 835 42) (L 348010 834 363) (L 389582 12 24) (L 389581 12 23) (L 175760 817 11) (L 175759 816 783) (L 389601 12 43);
R (L 347591 835 901) (L 347598 576 1010) (L 347568 835 464) (L 347567 835 36) (L 347566 834 358) (L 389373 11 2123) (L 389372 11 2122) (L 175792 817 10) (L 175791 816 782) (L 389389 11 2139);
R (L 347133 835 895) (L 347142 576 1003) (L 347108 835 458) (L 347107 835 30) (L 347106 834 353) (L 389165 11 1915) (L 389164 11 1914) (L 175820 817 9) (L 175819 816 781) (L 389182 11 1932);
R (L 346693 835 889) (L 346702 576 996) (L 346668 835 452) (L 346666 835 24) (L 346665 834 348) (L 388972 11 1722) (L 388971 11 1721) (L 175847 817 8) (L 175846 816 780) (L 388989 11 1739);
R (L 346233 835 883) (L 346240 576 989) (L 346208 835 446) (L 346207 835 18) (L 346206 834 343) (L 388773 11 1523) (L 388772 11 1522) (L 175875 817 7) (L 175874 816 779) (L 388789 11 1539);
R (L 345780 835 877) (L 345788 576 982) (L 345756 835 440) (L 345754 835 12) (L 345753 834 338) (L 388594 11 1344) (L 388593 11 1343) (L 175902 817 6) (L 175900 816 778) (L 388610 11 1360);
R (L 345328 835 865) (L 345335 576 968) (L 345302 835 428) (L 345301 835 0) (L 345300 834 328) (L 388418 11 1168) (L 388417 11 1167) (L 175931 817 5) (L 175930 816 777) (L 388434 11 1184);
R (L 344894 835 859) (L 344901 576 961) (L 344870 835 422) (L 344869 834 723) (L 344868 834 323) (L 388239 11 989) (L 388238 11 988) (L 175963 817 4) (L 175962 816 776) (L 388255 11 1005);
R (L 344472 835 853) (L 344479 576 954) (L 344449 835 416) (L 344448 834 717) (L 344447 834 318) (L 388051 11 801) (L 388050 11 800) (L 175991 817 3) (L 175990 816 775) (L 388067 11 817);
R (L 344046 835 847) (L 344053 576 947) (L 344022 835 410) (L 344021 834 711) (L 344020 834 313) (L 387849 11 599) (L 387848 11 598) (L 176018 817 2) (L 176017 816 774) (L 387866 11 616);
R (L 343645 835 841) (L 343653 576 940) (L 343622 835 404) (L 343621 834 705) (L 343620 834 308) (L 387667 11 417) (L 387666 11 416) (L 176045 817 1) (L 176044 816 773) (L 387683 11 433);
R (L 343198 835 835) (L 343206 576 933) (L 343173 835 398) (L 343172 834 699) (L 343171 834 303) (L 387450 11 200) (L 387449 11 199) (L 176072 817 0) (L 176071 816 772) (L 387466 11 216);
R (L 342766 835 829) (L 342774 576 926) (L 342742 835 392) (L 342740 834 693) (L 342739 834 298) (L 387242 10 2156) (L 387240 10 2154) (L 176102 816 936) (L 176101 816 771) (L 387259 11 9);
R (L 342343 835 823) (L 342351 576 919) (L 342317 835 386) (L 342316 834 687) (L 342315 834 293) (L 387042 10 1956) (L 387041 10 1955) (L 176133 816 935) (L 176132 816 770) (L 387059 10 1973);
R (L 341884 835 817) (L 341892 576 912) (L 341859 835 380) (L 341858 834 681) (L 341857 834 288) (L 386843 10 1757) (L 386842 10 1756) (L 176159 816 934) (L 176158 816 769) (L 386860 10 1774);
R (L 341441 835 811) (L 341450 576 905) (L 341416 835 374) (L 341415 834 675) (L 341414 834 283) (L 386661 10 1575) (L 386660 10 1574) (L 176187 816 933) (L 176185 816 768) (L 386677 10 1591);
R (L 340930 835 799) (L 341007 576 891) (L 340692 835 362) (L 340683 834 663) (L 340675 834 273) (L 386291 10 1205) (L 386284 10 1198) (L 176214 816 932) (L 176213 816 767) (L 386453 10 1367);
R (L 335579 835 793) (L 335651 576 884) (L 335366 835 356) (L 335358 834 657) (L 335350 834 268) (L 383603 9 739) (L 383599 9 735) (L 176241 816 931) (L 176240 816 766) (L 383710 9 846);
R (L 331061 835 787) (L 331131 576 877) (L 330859 835 350) (L 330852 834 651) (L 330844 834 263) (L 381873 8 1277) (L 381870 8 1274) (L 176273 816 930) (L 176272 816 765) (L 381941 8 1345);
R (L 325407 835 769) (L 325478 576 849) (L 325204 835 332) (L 325196 834 633) (L 325187 834 248) (L 380012 7 1666) (L 380011 7 1665) (L 176303 816 929) (L 176302 816 764) (L 380075 7 1729);
R (L 319899 835 757) (L 319970 576 842) (L 319681 835 320) (L 319673 834 621) (L 319665 834 238) (L 378413 7 67) (L 378409 7 63) (L 176330 816 928) (L 176329 816 763) (L 378488 7 142);
R (L 314170 835 751) (L 314243 576 835) (L 313955 835 314) (L 313946 834 615) (L 313939 834 233) (L 376686 6 628) (L 376682 6 624) (L 176358 816 927) (L 176357 816 762) (L 376760 6 702);
R (L 308493 835 745) (L 308563 576 828) (L 308273 835 308) (L 308265 834 609) (L 308257 834 228) (L 374976 5 1207) (L 374975 5 1206) (L 176385 816 926) (L 176384 816 761) (L 375052 5 1283);
R (L 302994 835 739) (L 303066 576 821) (L 302778 835 302) (L 302769 834 603) (L 302761 834 223) (L 373328 4 1847) (L 373324 4 1843) (L 176413 816 925) (L 176412 816 760) (L 373402 4 1921);
R (L 297588 835 733) (L 297659 576 814) (L 297371 835 296) (L 297363 834 597) (L 297356 834 218) (L 371703 4 222) (L 371700 4 219) (L 176444 816 924) (L 176443 816 759) (L 371776 4 295);
R (L 292256 835 727) (L 292326 576 807) (L 292041 835 290) (L 292033 834 591) (L 292025 834 213) (L 371080 3 1908) (L 371079 3 1907) (L 176473 816 923) (L 176472 816 758) (L 371096 3 1924);
R (L 286832 835 715) (L 286909 576 793) (L 286593 835 278) (L 286585 834 579) (L 286577 834 203) (L 369925 3 753) (L 369919 3 747) (L 176500 816 922) (L 176499 816 757) (L 370109 3 937);
R (L 281880 835 709) (L 281917 576 786) (L 281760 835 272) (L 281756 834 573) (L 281752 834 198) (L 367623 2 750) (L 367621 2 748) (L 176529 816 921) (L 176528 816 756) (L 367672 2 799);
R (L 279181 835 703) (L 279246 576 779) (L 278981 835 266) (L 278972 834 567) (L 278964 834 193) (L 367103 2 230) (L 367098 2 225) (L 176556 816 920) (L 176555 816 755) (L 367172 2 299);
R (L 273912 835 697) (L 273984 576 772) (L 273697 835 260) (L 273690 834 561) (L 273683 834 188) (L 365928 1 1324) (L 365926 1 1322) (L 176584 816 919) (L 176583 816 754) (L 365976 1 1372);
R (L 359559 835 691) (L 359623 576 765) (L 359437 835 254) (L 359431 834 555) (L 359421 834 183) (L 394708 14 535) (L 394703 14 530) (L 176615 816 918) (L 176614 816 753) (L 394796 14 623);
R (L 355242 836 157) (L 355309 577 137) (L 355125 835 632) (L 355121 835 204) (L 355111 834 498) (L 392723 13 858) (L 392720 13 855) (L 176643 816 917) (L 176642 816 752) (L 392789 13 924);
R (L 350823 836 91) (L 350883 577 56) (L 350698 835 566) (L 350687 835 138) (L 350682 834 443) (L 390754 12 1196) (L 390744 12 1186) (L 176671 816 916) (L 176670 816 751) (L 390855 12 1297);
R (L 346448 836 25) (L 346479 576 1052) (L 346276 835 500) (L 346271 835 72) (L 346266 834 388) (L 388809 11 1559) (L 388805 11 1555) (L 176699 816 915) (L 176698 816 750) (L 388933 11 1683);
R (L 342061 835 871) (L 342097 576 975) (L 341855 835 434) (L 341848 835 6) (L 341840 834 333) (L 386841 10 1755) (L 386840 10 1754) (L 176726 816 914) (L 176725 816 749) (L 386974 10 1888);
R (L 300221 835 805) (L 300891 576 898) (L 298140 835 368) (L 298069 834 669) (L 297993 834 278) (L 371931 4 450) (L 371909 4 428) (L 176756 816 913) (L 176754 816 748) (L 372625 4 1144);
R (L 344211 835 721) (L 344688 576 800) (L 342516 835 284) (L 342457 834 585) (L 342382 834 208) (L 387165 10 2079) (L 387119 10 2033) (L 176786 816 912) (L 176785 816 747) (L 387998 11 748);
R (L 335002 835 763) (L 335008 576 856) (L 334977 835 326) (L 334976 834 627) (L 334975 834 243) (L 383401 9 537) (L 383400 9 536) (L 176814 816 911) (L 176813 816 746) (L 383417 9 553);
R (L 334555 835 781) (L 334531 576 870) (L 334524 835 344) (L 334523 834 645) (L 334522 834 258) (L 383218 9 354) (L 383217 9 353) (L 176841 816 910) (L 176840 816 745) (L 383234 9 370);
R (L 333642 835 775) (L 333612 576 863) (L 333616 835 338) (L 333611 834 639) (L 333609 834 253) (L 382879 9 15) (L 382878 9 14) (L 176874 816 909) (L 176873 816 744) (L 382896 9 32)].
Definition pages:=[576; 577; 816; 817; 834; 835; 836]%nat.
Definition z:=L 0 0 0.
Definition row q:=nth (Z.to_nat q) rows (R z z z z z z z z z z).
Definition active:=Eval vm_compute in map (fun n=>existsb (Nat.eqb n) pages) (seq 0 857).
Definition test f q:=
 let r:=row q in let p:=port q in let e:=PipelineLoadWakeCapture.ew_pin q in
 let n:=PipelineLoadDevice.amount q in
 cached (u0 r) && drive f (p 10%nat) 32 (VExprCond (op (p 8%nat)) (op (selected r)) (op (u0 r))) && (id (cause r)=?id (PipelineWriteParkPins.pin q 9%nat)) &&
 (id (p 8%nat)=?id (NpcDeepLdGate.wake (NpcDeepLdGate.route q))) &&
 (id (placed r)=?id (datum (rp (path_at q)))) &&
 (id e=?PipelineLoadWakePins.ew q) &&
 widthb f (cause r) 1 && widthb f (raw r) 32 && cached (u1 r) && cached (u2 r) &&
 drive f (selected r) 32 (VExprCond (op (cause r)) (op (hold r)) (op (p 0%nat))) &&
 drive f (hold r) 32 (VExprCond (op (p 8%nat)) (op (mid r)) (op (u1 r))) &&
 drive f (mid r) 32 (VExprCond (op (cause r)) (op (inner r)) (op (u2 r))) &&
 drive f (inner r) 32 (VExprCond (tap_expr 1 (t e 43 32)) (tap_expr 32 (t e 43 0)) (op (p 0%nat))) &&
 drive f (placed r) 32 (VExprBinOp VBinShl (op (raw r)) (VExprCond (VExprBinOp VBinLt n (RV.lit 32 32)) n (RV.lit 32 32))).
Lemma checked:forallb (fun n=>test (ResultCheck.cache active) (Z.of_nat n)) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
End PipelineLoadHeldWakePins.
