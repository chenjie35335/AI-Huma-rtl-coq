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
Module PipelineLoadHeldCache.
Import PipelineLoadShifted PipelineLoadExtend NpcDeepLdIqLsuDataPins.
Record bundle:=Pins {group_at:group; address:link; dummy:link}.
Definition rows:=[
Pins (Row (L 245622 855 771) 3 0 (L 129674 364 276) (L 358759 4 319) (L 358758 4 318) (L 129675 377 5) (L 129676 377 6) (L 394351 14 178) (L 358757 379 94)) (L 245627 855 776) (L 394352 14 179);
Pins (Row (L 245897 855 1046) 3 0 (L 130098 364 275) (L 358311 4 338) (L 358310 4 337) (L 130099 377 3) (L 130101 377 4) (L 394168 13 2303) (L 358309 379 93)) (L 245902 855 1051) (L 394169 13 2304);
Pins (Row (L 246172 855 1321) 3 0 (L 130508 364 274) (L 357876 4 357) (L 357875 4 356) (L 130509 377 1) (L 130510 377 2) (L 393978 13 2113) (L 357874 379 92)) (L 246177 855 1326) (L 393979 13 2114);
Pins (Row (L 246447 855 1596) 3 0 (L 130921 364 273) (L 357462 4 376) (L 357461 4 375) (L 130922 376 86) (L 130923 377 0) (L 393791 13 1926) (L 357459 379 91)) (L 246452 855 1601) (L 393792 13 1927);
Pins (Row (L 246722 856 212) 3 0 (L 131328 364 272) (L 357035 4 395) (L 357034 4 394) (L 131329 376 84) (L 131330 376 85) (L 393597 13 1732) (L 357033 379 90)) (L 246727 856 217) (L 393598 13 1733);
Pins (Row (L 246997 856 487) 3 0 (L 131713 364 271) (L 356614 4 414) (L 356613 4 413) (L 131715 376 82) (L 131716 376 83) (L 393405 13 1540) (L 356612 379 89)) (L 247002 856 492) (L 393406 13 1541);
Pins (Row (L 247122 856 612) 3 0 (L 132147 364 270) (L 356163 4 433) (L 356162 4 432) (L 132148 376 80) (L 132149 376 81) (L 393187 13 1322) (L 356161 379 88)) (L 247127 856 617) (L 393188 13 1323);
Pins (Row (L 247147 856 637) 3 0 (L 132534 364 269) (L 355709 4 452) (L 355708 4 451) (L 132535 376 78) (L 132536 376 79) (L 392981 13 1116) (L 355707 379 87)) (L 247152 856 642) (L 392982 13 1117);
Pins (Row (L 247172 856 662) 3 0 (L 132898 364 268) (L 355258 4 471) (L 355257 4 470) (L 132899 376 76) (L 132900 376 77) (L 392792 13 927) (L 355256 379 86)) (L 247177 856 667) (L 392793 13 928);
Pins (Row (L 247197 856 687) 3 0 (L 133293 364 267) (L 354808 4 490) (L 354807 4 489) (L 133294 376 74) (L 133295 376 75) (L 392593 13 728) (L 354806 379 85)) (L 247202 856 692) (L 392594 13 729);
Pins (Row (L 245647 855 796) 3 0 (L 133682 364 265) (L 354358 4 509) (L 354357 4 508) (L 133683 376 70) (L 133684 376 71) (L 392415 13 550) (L 354356 379 83)) (L 245652 855 801) (L 392416 13 551);
Pins (Row (L 245672 855 821) 3 0 (L 134103 364 264) (L 353945 4 528) (L 353944 4 527) (L 134104 376 68) (L 134106 376 69) (L 392232 13 367) (L 353943 379 82)) (L 245677 855 826) (L 392233 13 368);
Pins (Row (L 245697 855 846) 3 0 (L 134541 364 263) (L 353502 4 547) (L 353501 4 546) (L 134542 376 66) (L 134543 376 67) (L 392040 13 175) (L 353500 379 81)) (L 245702 855 851) (L 392041 13 176);
Pins (Row (L 245722 855 871) 3 0 (L 134948 364 262) (L 353097 4 566) (L 353096 4 565) (L 134949 376 64) (L 134950 376 65) (L 391860 12 2302) (L 353095 379 80)) (L 245727 855 876) (L 391861 12 2303);
Pins (Row (L 245747 855 896) 3 0 (L 135343 364 261) (L 352671 4 585) (L 352670 4 584) (L 135344 376 62) (L 135345 376 63) (L 391667 12 2109) (L 352669 379 79)) (L 245752 855 901) (L 391668 12 2110);
Pins (Row (L 245772 855 921) 3 0 (L 135742 364 260) (L 352248 4 604) (L 352247 4 603) (L 135743 376 60) (L 135744 376 61) (L 391478 12 1920) (L 352246 379 78)) (L 245777 855 926) (L 391479 12 1921);
Pins (Row (L 245797 855 946) 3 0 (L 136135 364 259) (L 351794 4 623) (L 351793 4 622) (L 136136 376 58) (L 136137 376 59) (L 391259 12 1701) (L 351792 379 77)) (L 245802 855 951) (L 391260 12 1702);
Pins (Row (L 245822 855 971) 3 0 (L 136539 364 258) (L 351350 4 642) (L 351349 4 641) (L 136540 376 56) (L 136541 376 57) (L 391060 12 1502) (L 351348 379 76)) (L 245827 855 976) (L 391061 12 1503);
Pins (Row (L 245847 855 996) 3 0 (L 136975 364 257) (L 350899 4 661) (L 350898 4 660) (L 136976 376 54) (L 136978 376 55) (L 390871 12 1313) (L 350897 379 75)) (L 245852 855 1001) (L 390872 12 1314);
Pins (Row (L 245872 855 1021) 3 0 (L 137401 364 256) (L 350440 4 680) (L 350439 4 679) (L 137402 376 52) (L 137403 376 53) (L 390667 12 1109) (L 350438 379 74)) (L 245877 855 1026) (L 390668 12 1110);
Pins (Row (L 245922 855 1071) 3 0 (L 137795 364 255) (L 349996 4 699) (L 349995 4 698) (L 137796 376 50) (L 137797 376 51) (L 390495 12 937) (L 349994 379 73)) (L 245927 855 1076) (L 390496 12 938);
Pins (Row (L 245947 855 1096) 3 0 (L 138183 364 253) (L 349551 4 718) (L 349550 4 717) (L 138184 376 46) (L 138185 376 47) (L 390315 12 757) (L 349549 379 71)) (L 245952 855 1101) (L 390316 12 758);
Pins (Row (L 245972 855 1121) 3 0 (L 138583 364 252) (L 349109 4 737) (L 349108 4 736) (L 138584 376 44) (L 138585 376 45) (L 390124 12 566) (L 349107 379 70)) (L 245977 855 1126) (L 390125 12 567);
Pins (Row (L 245997 855 1146) 3 0 (L 138975 364 251) (L 348704 4 756) (L 348703 4 755) (L 138976 376 42) (L 138977 376 43) (L 389943 12 385) (L 348702 379 69)) (L 246002 855 1151) (L 389944 12 386);
Pins (Row (L 246022 855 1171) 3 0 (L 139410 364 250) (L 348299 4 775) (L 348298 4 774) (L 139411 376 40) (L 139412 376 41) (L 389749 12 191) (L 348297 379 68)) (L 246027 855 1176) (L 389750 12 192);
Pins (Row (L 246047 855 1196) 3 0 (L 139844 364 249) (L 347886 4 794) (L 347885 4 793) (L 139846 376 38) (L 139847 376 39) (L 389564 12 6) (L 347884 379 67)) (L 246052 855 1201) (L 389565 12 7);
Pins (Row (L 246072 855 1221) 3 0 (L 140247 364 248) (L 347437 4 813) (L 347435 4 812) (L 140248 376 36) (L 140249 376 37) (L 389348 11 2098) (L 347434 379 66)) (L 246077 855 1226) (L 389350 11 2100);
Pins (Row (L 246097 855 1246) 3 0 (L 140628 364 247) (L 346983 4 832) (L 346982 4 831) (L 140629 376 34) (L 140630 376 35) (L 389146 11 1896) (L 346981 379 65)) (L 246102 855 1251) (L 389147 11 1897);
Pins (Row (L 246122 855 1271) 3 0 (L 141028 364 246) (L 346540 4 851) (L 346539 4 850) (L 141029 376 32) (L 141030 376 33) (L 388958 11 1708) (L 346538 379 64)) (L 246127 855 1276) (L 388959 11 1709);
Pins (Row (L 246147 855 1296) 3 0 (L 141414 364 245) (L 346080 4 870) (L 346079 4 869) (L 141415 376 30) (L 141416 376 31) (L 388757 11 1507) (L 346078 379 63)) (L 246152 855 1301) (L 388758 11 1508);
Pins (Row (L 246197 855 1346) 3 0 (L 141852 364 244) (L 345627 4 889) (L 345626 4 888) (L 141853 376 28) (L 141854 376 29) (L 388582 11 1332) (L 345625 379 62)) (L 246202 855 1351) (L 388583 11 1333);
Pins (Row (L 246222 855 1371) 3 0 (L 142287 364 242) (L 345181 4 908) (L 345180 4 907) (L 142288 376 24) (L 142289 376 25) (L 388405 11 1155) (L 345179 379 60)) (L 246227 855 1376) (L 388406 11 1156);
Pins (Row (L 246247 855 1396) 3 0 (L 142686 364 241) (L 344738 4 927) (L 344737 4 926) (L 142687 376 22) (L 142688 376 23) (L 388218 11 968) (L 344736 379 59)) (L 246252 855 1401) (L 388219 11 969);
Pins (Row (L 246272 855 1421) 3 0 (L 143070 364 240) (L 344328 4 946) (L 344327 4 945) (L 143071 376 20) (L 143072 376 21) (L 388035 11 785) (L 344326 379 58)) (L 246277 855 1426) (L 388036 11 786);
Pins (Row (L 246297 855 1446) 3 0 (L 143470 364 239) (L 343902 4 965) (L 343901 4 964) (L 143471 376 18) (L 143472 376 19) (L 387834 11 584) (L 343900 379 57)) (L 246302 855 1451) (L 387835 11 585);
Pins (Row (L 246322 855 1471) 3 0 (L 143853 364 238) (L 343496 4 984) (L 343495 4 983) (L 143855 376 16) (L 143856 376 17) (L 387647 11 397) (L 343494 379 56)) (L 246327 855 1476) (L 387648 11 398);
Pins (Row (L 246347 855 1496) 3 0 (L 144287 364 237) (L 343045 4 1003) (L 343044 4 1002) (L 144288 376 14) (L 144289 376 15) (L 387428 11 178) (L 343043 379 55)) (L 246352 855 1501) (L 387429 11 179);
Pins (Row (L 246372 855 1521) 3 0 (L 144724 364 236) (L 342626 4 1022) (L 342625 4 1021) (L 144725 376 12) (L 144726 376 13) (L 387223 10 2137) (L 342624 379 54)) (L 246377 855 1526) (L 387224 10 2138);
Pins (Row (L 246397 855 1546) 3 0 (L 145125 364 235) (L 342190 4 1041) (L 342189 4 1040) (L 145126 376 10) (L 145127 376 11) (L 387027 10 1941) (L 342188 379 53)) (L 246402 855 1551) (L 387028 10 1942);
Pins (Row (L 246422 855 1571) 3 0 (L 145515 364 234) (L 341731 4 1060) (L 341730 4 1059) (L 145516 376 8) (L 145517 376 9) (L 386828 10 1742) (L 341729 379 52)) (L 246427 855 1576) (L 386829 10 1743);
Pins (Row (L 246472 855 1621) 3 0 (L 145911 364 233) (L 341289 4 1079) (L 341287 4 1078) (L 145912 376 6) (L 145913 376 7) (L 386648 10 1562) (L 341286 379 51)) (L 246477 855 1626) (L 386649 10 1563);
Pins (Row (L 246497 855 1646) 3 0 (L 146296 364 231) (L 339398 4 1098) (L 339394 4 1097) (L 146297 376 2) (L 146298 376 3) (L 385507 10 421) (L 339386 379 49)) (L 246502 855 1651) (L 385513 10 427);
Pins (Row (L 246522 856 12) 3 0 (L 146723 364 229) (L 334336 4 1117) (L 334331 4 1116) (L 146724 375 220) (L 146725 375 221) (L 383182 9 318) (L 334325 379 47)) (L 246527 856 17) (L 383184 9 320);
Pins (Row (L 246547 856 37) 3 0 (L 147159 364 227) (L 329586 4 1136) (L 329581 4 1135) (L 147160 375 216) (L 147161 375 217) (L 381459 8 863) (L 329573 379 45)) (L 246552 856 42) (L 381460 8 864);
Pins (Row (L 246572 856 62) 3 0 (L 147565 364 226) (L 324004 4 1155) (L 324000 4 1154) (L 147566 375 214) (L 147567 375 215) (L 379732 7 1386) (L 323992 379 44)) (L 246577 856 67) (L 379739 7 1393);
Pins (Row (L 246597 856 87) 3 0 (L 147957 364 225) (L 318455 4 1174) (L 318451 4 1173) (L 147959 375 212) (L 147960 375 213) (L 378076 6 2018) (L 318443 379 43)) (L 246602 856 92) (L 378080 6 2022);
Pins (Row (L 246622 856 112) 3 0 (L 148358 364 224) (L 312724 4 1193) (L 312720 4 1192) (L 148359 375 210) (L 148360 375 211) (L 376344 6 286) (L 312711 379 42)) (L 246627 856 117) (L 376349 6 291);
Pins (Row (L 246647 856 137) 3 0 (L 148747 364 223) (L 307047 4 1212) (L 307042 4 1211) (L 148748 375 208) (L 148749 375 209) (L 374640 5 871) (L 307035 379 41)) (L 246652 856 142) (L 374644 5 875);
Pins (Row (L 246672 856 162) 3 0 (L 149157 364 222) (L 301656 4 1231) (L 301653 4 1230) (L 149158 375 206) (L 149161 375 207) (L 373023 4 1542) (L 301644 379 40)) (L 246677 856 167) (L 373027 4 1546);
Pins (Row (L 246697 856 187) 3 0 (L 149595 364 221) (L 296253 4 1250) (L 296249 4 1249) (L 149596 375 204) (L 149597 375 205) (L 371396 3 2224) (L 296241 379 39)) (L 246702 856 192) (L 371400 3 2228);
Pins (Row (L 246747 856 237) 3 0 (L 150015 364 220) (L 290930 4 1269) (L 290926 4 1268) (L 150016 375 202) (L 150017 375 203) (L 371068 3 1896) (L 290918 379 38)) (L 246752 856 242) (L 371069 3 1897);
Pins (Row (L 246772 856 262) 3 0 (L 150407 364 218) (L 285444 4 1288) (L 285440 4 1287) (L 150408 375 198) (L 150409 375 199) (L 369392 3 220) (L 285430 379 36)) (L 246777 856 267) (L 369403 3 231);
Pins (Row (L 246797 856 287) 3 0 (L 150801 364 217) (L 281049 4 1307) (L 281048 4 1306) (L 150802 375 196) (L 150803 375 197) (L 367545 2 672) (L 281047 379 35)) (L 246802 856 292) (L 367546 2 673);
Pins (Row (L 246822 856 312) 3 0 (L 151198 364 215) (L 278040 4 1326) (L 278036 4 1325) (L 151199 375 192) (L 151200 375 193) (L 366775 1 2171) (L 278028 379 33)) (L 246827 856 317) (L 366781 1 2177);
Pins (Row (L 246847 856 337) 3 0 (L 151593 364 214) (L 272692 4 1345) (L 272688 4 1344) (L 151594 375 190) (L 151595 375 191) (L 365560 1 956) (L 272681 379 32)) (L 246852 856 342) (L 365566 1 962);
Pins (Row (L 246872 856 362) 3 0 (L 152028 364 277) (L 358623 4 1364) (L 358619 4 1363) (L 152030 377 7) (L 152031 377 8) (L 394292 14 119) (L 358613 379 95)) (L 246877 856 367) (L 394299 14 126);
Pins (Row (L 246897 856 387) 3 0 (L 152467 364 266) (L 354200 4 1383) (L 354196 4 1382) (L 152468 376 72) (L 152469 376 73) (L 392324 13 459) (L 354185 379 84)) (L 246902 856 392) (L 392336 13 471);
Pins (Row (L 246922 856 412) 3 0 (L 152863 364 254) (L 349775 5 12) (L 349769 5 11) (L 152864 376 48) (L 152865 376 49) (L 390376 12 818) (L 349762 379 72)) (L 246927 856 417) (L 390381 12 823);
Pins (Row (L 246947 856 437) 3 0 (L 153258 364 243) (L 345358 5 31) (L 345355 5 30) (L 153259 376 26) (L 153260 376 27) (L 388440 11 1190) (L 345348 379 61)) (L 246952 856 442) (L 388443 11 1193);
Pins (Row (L 246972 856 462) 3 0 (L 153654 364 232) (L 340132 5 50) (L 340091 5 49) (L 153655 376 4) (L 153656 376 5) (L 385872 10 786) (L 340008 379 50)) (L 246977 856 467) (L 385947 10 861);
Pins (Row (L 247022 856 512) 3 0 (L 154058 364 219) (L 287233 5 69) (L 287190 5 68) (L 154059 375 200) (L 154060 375 201) (L 370183 3 1011) (L 287119 379 37)) (L 247027 856 517) (L 370258 3 1086);
Pins (Row (L 247047 856 537) 3 0 (L 154461 364 216) (L 347329 5 88) (L 346995 5 87) (L 154462 375 194) (L 154463 375 195) (L 388902 11 1652) (L 346413 379 34)) (L 247052 856 542) (L 389307 11 2057);
Pins (Row (L 247072 856 562) 3 0 (L 154869 364 230) (L 334858 5 107) (L 334857 5 106) (L 154870 376 0) (L 154871 376 1) (L 383388 9 524) (L 334856 379 48)) (L 247077 856 567) (L 383389 9 525);
Pins (Row (L 247097 856 587) 3 0 (L 155286 364 228) (L 333951 5 126) (L 333950 5 125) (L 155287 375 218) (L 155288 375 219) (L 383068 9 204) (L 333949 379 46)) (L 247102 856 592) (L 383069 9 205)].
Definition pages:=[574;4; 5; 364; 375; 376; 377; 379; 855; 856]%nat.
Definition row q:=nth (Z.to_nat q) rows (Pins (PipelineLoadExpandPins.forward 14) (L 0 0 0) (L 0 0 0)).
Definition page_mask:=Eval vm_compute in map (fun n=>existsb (Nat.eqb n) pages) (seq 0 857).
Definition audit g f p:=
 properb f 2 (low p) && properb f 1 (high p) && widthb f (arg p) 32 &&
 drive f (byte p) 1 (VExprUniOp VUniNot (tap_expr 2 (low p))) &&
 drive f (half p) 1 (VExprBinOp VBinEq (tap_expr 2 (low p)) (RV.lit 2 1)) &&
 drive f (ub p) 32 (ext true (tap_expr 1 (high p)) (arg p)) &&
 drive f (uh p) 32 (ext false (tap_expr 1 (high p)) (arg p)) &&
 g (unk p) &&
 drive f (result p) 32 (PipelineWriteParkPins.choice (byte p) (half p) (unk p) (ub p) (uh p) (arg p)).
Definition test f g n:=let q:=Z.of_nat n in let r:=row q in let p:=group_at r in
 audit g f p && (id (meta p)=?LdOwnerRead.ff q 4) && (off p=?0) &&
 (id (address r)=?LdOwnerRead.ff q 9) && properb f 2 (t (address r) 32 0) &&
 drive f (arg p) 32 (VExprBinOp VBinShr (op (PipelineLoadWordPins.y (PipelineLoadWordPins.row q)))
    (NativeStore.join 5 3 (tap_expr 2 (t (address r) 32 0)) (RV.lit 3 0))) &&
 drive f (port q 2%nat) 32 (VExprCond (op (port q 1%nat)) (op (result p)) (op (dummy r))) && g (dummy r).
Lemma checked:forallb (test (ResultCheck.cache page_mask) PipelineLoadRawBypass.cached) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
End PipelineLoadHeldCache.
