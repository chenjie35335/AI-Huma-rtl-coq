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
From Huma Require Import HumaDutPipelineLoadHeldWakePins HumaDutPipelineLoadHeldRetry.
From Huma Require Import HumaDutPipelineLoadHeldWakeBus.
From Huma Require Import HumaDutPipelineLoadHeldCache HumaDutPipelineLoadHeldLatePins HumaDutPipelineWritePriority HumaDutPipelineLoadWbd.
Module PipelineLoadHeldEarlyPins.
Import PipelineLoadShifted PipelineLoadWakeSetPins PipelineLoadHeldLatePins.
Definition groups:=[
R (Row (L 245601 855 750) 3 0 (L 175063 812 676) (L 359060 12 449) (L 359059 12 448) (L 129552 814 162) (L 129553 814 163) (L 394366 14 193) (L 358875 815 208)) (Row (L 245601 855 750) 3 0 (L 175064 524 226) (L 359060 12 449) (L 359059 12 448) (L 129556 525 143) (L 129558 525 144) (L 394361 14 188) (L 358868 526 940)) (L 175065 814 164) (L 175065 814 164) (L 358878 830 305) (L 394369 14 196) (L 358877 829 830) (L 394368 14 195) (L 394367 14 194) (L 358869 531 481) (L 394363 14 190) (L 394362 14 189);
R (Row (L 245590 855 739) 3 0 (L 175059 812 680) (L 359293 12 438) (L 359292 12 437) (L 129489 814 168) (L 129490 814 169) (L 394504 14 331) (L 359109 815 212)) (Row (L 245590 855 739) 3 0 (L 175060 524 221) (L 359293 12 438) (L 359292 12 437) (L 129493 525 137) (L 129494 525 138) (L 394499 14 326) (L 359101 526 934)) (L 175061 814 170) (L 175061 814 170) (L 359112 830 311) (L 394507 14 334) (L 359110 829 836) (L 394506 14 333) (L 394505 14 332) (L 359103 531 477) (L 394501 14 328) (L 394500 14 327);
R (Row (L 245579 855 728) 3 0 (L 175055 812 684) (L 359532 12 427) (L 359531 12 426) (L 129428 814 174) (L 129429 814 175) (L 394646 14 473) (L 359338 815 216)) (Row (L 245579 855 728) 3 0 (L 175056 524 216) (L 359532 12 427) (L 359531 12 426) (L 129432 525 131) (L 129433 525 132) (L 394641 14 468) (L 359330 526 928)) (L 175057 814 176) (L 175057 814 176) (L 359340 830 317) (L 394649 14 476) (L 359339 829 842) (L 394648 14 475) (L 394647 14 474) (L 359331 531 473) (L 394643 14 470) (L 394642 14 469);
R (Row (L 245568 855 717) 3 0 (L 175050 812 688) (L 359770 12 416) (L 359769 12 415) (L 129364 814 180) (L 129366 814 181) (L 394805 14 632) (L 359578 815 220)) (Row (L 245568 855 717) 3 0 (L 175051 524 147) (L 359770 12 416) (L 359769 12 415) (L 129369 525 61) (L 129370 525 62) (L 394799 14 626) (L 359570 526 794)) (L 175052 814 182) (L 175052 814 182) (L 359580 830 323) (L 394808 14 635) (L 359579 829 848) (L 394807 14 634) (L 394806 14 633) (L 359571 531 341) (L 394801 14 628) (L 394800 14 627)].
Definition wires:=[
(L 325653 816 510);
(L 325721 816 148);
(L 325793 815 560);
(L 325855 815 232);
(L 320156 816 509);
(L 320231 816 147);
(L 320304 815 559);
(L 320370 815 231);
(L 314487 816 508);
(L 314562 816 146);
(L 314637 815 558);
(L 314706 815 230);
(L 308748 816 507);
(L 308823 816 145);
(L 308899 815 557);
(L 308966 815 229);
(L 303252 816 505);
(L 303326 816 143);
(L 303402 815 555);
(L 303469 815 227);
(L 297848 816 504);
(L 297922 816 142);
(L 297997 815 554);
(L 298064 815 226);
(L 292512 816 503);
(L 292587 816 141);
(L 292660 815 553);
(L 292727 815 225);
(L 287093 816 502);
(L 287166 816 140);
(L 287247 815 552);
(L 287325 815 224);
(L 282021 816 501);
(L 282092 816 139);
(L 282169 815 551);
(L 282238 815 223);
(L 279407 816 500);
(L 279483 816 138);
(L 279552 815 550);
(L 279599 815 222);
(L 274166 816 499);
(L 274239 816 137);
(L 274313 815 549);
(L 274378 815 221);
(L 359755 816 562);
(L 359790 816 200);
(L 359864 815 612);
(L 359931 815 284);
(L 355499 816 561);
(L 355578 816 199);
(L 355601 815 611);
(L 355636 815 283);
(L 351079 816 560);
(L 351148 816 198);
(L 351221 815 610);
(L 351242 815 282);
(L 346653 816 558);
(L 346735 816 196);
(L 346807 815 608);
(L 346866 815 280);
(L 342230 816 557);
(L 342305 816 195);
(L 342387 815 607);
(L 342456 815 279);
(L 302680 816 506);
(L 303439 816 144);
(L 304178 815 556);
(L 304857 815 228);
(L 346177 816 559);
(L 346846 816 197);
(L 347396 815 609);
(L 347967 815 281);
(L 335035 816 556);
(L 335043 816 194);
(L 335051 815 606);
(L 335057 815 278);
(L 334580 816 555);
(L 334588 816 193);
(L 334596 815 605);
(L 334602 815 277);
(L 333665 816 554);
(L 333673 816 192);
(L 333681 815 604);
(L 333689 815 276);
(L 333554 816 553);
(L 333561 816 191);
(L 333568 815 603);
(L 333574 815 275);
(L 333511 816 552);
(L 333519 816 190);
(L 333526 815 602);
(L 333532 815 274);
(L 333469 816 551);
(L 333476 816 189);
(L 333483 815 601);
(L 333489 815 273);
(L 333000 816 550);
(L 333007 816 188);
(L 333014 815 600);
(L 333020 815 272);
(L 332958 816 549);
(L 332965 816 187);
(L 332972 815 599);
(L 332978 815 271);
(L 332918 816 548);
(L 332926 816 186);
(L 332933 815 598);
(L 332939 815 270);
(L 332876 816 547);
(L 332883 816 185);
(L 332890 815 597);
(L 332896 815 269);
(L 332834 816 546);
(L 332841 816 184);
(L 332848 815 596);
(L 332854 815 268);
(L 332671 816 545);
(L 332679 816 183);
(L 332687 815 595);
(L 332693 815 267);
(L 332436 816 544);
(L 332444 816 182);
(L 332452 815 594);
(L 332459 815 266);
(L 332300 816 543);
(L 332308 816 181);
(L 332316 815 593);
(L 332323 815 265);
(L 332156 816 542);
(L 332163 816 180);
(L 332170 815 592);
(L 332176 815 264);
(L 332113 816 541);
(L 332121 816 179);
(L 332129 815 591);
(L 332135 815 263);
(L 332065 816 540);
(L 332073 816 178);
(L 332081 815 590);
(L 332088 815 262);
(L 332017 816 539);
(L 332025 816 177);
(L 332033 815 589);
(L 332040 815 261);
(L 331918 816 538);
(L 331925 816 176);
(L 331932 815 588);
(L 331938 815 260);
(L 331870 816 537);
(L 331878 816 175);
(L 331887 815 587);
(L 331893 815 259);
(L 331817 816 536);
(L 331824 816 174);
(L 331832 815 586);
(L 331839 815 258);
(L 331774 816 535);
(L 331782 816 173);
(L 331790 815 585);
(L 331796 815 257);
(L 331728 816 534);
(L 331735 816 172);
(L 331742 815 584);
(L 331749 815 256);
(L 331681 816 533);
(L 331689 816 171);
(L 331696 815 583);
(L 331702 815 255);
(L 331637 816 532);
(L 331645 816 170);
(L 331653 815 582);
(L 331659 815 254);
(L 331590 816 531);
(L 331598 816 169);
(L 331605 815 581);
(L 331613 815 253);
(L 331545 816 530);
(L 331552 816 168);
(L 331559 815 580);
(L 331566 815 252);
(L 331505 816 529);
(L 331513 816 167);
(L 331520 815 579);
(L 331526 815 251);
(L 331459 816 528);
(L 331467 816 166);
(L 331474 815 578);
(L 331480 815 250);
(L 331229 816 527);
(L 331237 816 165);
(L 331245 815 577);
(L 331251 815 249);
(L 331057 816 526);
(L 331065 816 164);
(L 331073 815 576);
(L 331079 815 248);
(L 331009 816 525);
(L 331017 816 163);
(L 331024 815 575);
(L 331030 815 247);
(L 330961 816 524);
(L 330969 816 162);
(L 330977 815 574);
(L 330984 815 246);
(L 330884 816 523);
(L 330892 816 161);
(L 330900 815 573);
(L 330907 815 245);
(L 330837 816 522);
(L 330845 816 160);
(L 330853 815 572);
(L 330860 815 244);
(L 330760 816 521);
(L 330767 816 159);
(L 330775 815 571);
(L 330781 815 243);
(L 330716 816 520);
(L 330723 816 158);
(L 330731 815 570);
(L 330738 815 242);
(L 330642 816 519);
(L 330650 816 157);
(L 330657 815 569);
(L 330664 815 241);
(L 330544 816 518);
(L 330552 816 156);
(L 330559 815 568);
(L 330566 815 240);
(L 330434 816 517);
(L 330442 816 155);
(L 330450 815 567);
(L 330456 815 239);
(L 330392 816 516);
(L 330399 816 154);
(L 330407 815 566);
(L 330413 815 238);
(L 330339 816 515);
(L 330347 816 153);
(L 330354 815 565);
(L 330361 815 237);
(L 330155 816 514);
(L 330163 816 152);
(L 330171 815 564);
(L 330177 815 236);
(L 330113 816 513);
(L 330120 816 151);
(L 330128 815 563);
(L 330135 815 235);
(L 329682 816 512);
(L 329689 816 150);
(L 329697 815 562);
(L 329704 815 234);
(L 329637 816 511);
(L 329645 816 149);
(L 329653 815 561);
(L 329660 815 233)].
Definition pages:=[12; 46; 47; 314; 524; 525; 526; 531; 533; 534; 808; 812; 814; 815; 816; 829; 830; 833; 834; 855]%nat.
Definition stage n:=nth (n-1) groups (R (PipelineLoadExpandPins.forward 14) (PipelineLoadExpandPins.forward 14) z z z z z z z z z z).
Definition node_at q n:=nth (4*Z.to_nat q+(n-1)) wires z.
Definition active:=Eval vm_compute in map (fun n=>existsb (Nat.eqb n) pages) (seq 0 857).
Definition lane n:=(18-n)%nat.
Definition controller q n:=PipelineLoadRawBypass.guard (PipelineLoadRawBypass.arm (PipelineLoadWbd.port_at q (lane n))).
Definition test f g q n:=let b:=stage n in let p:=pin q n in
 let a:=addr b in let d:=dat b in
 PipelineLoadHeldCache.audit g f a && PipelineLoadHeldCache.audit g f d &&
 (id (meta a)=?id (meta (PipelineLoadExpandPins.forward (lane n)))) && (off a=?0) &&
 (id (meta d)=?id (meta (PipelineLoadExpandPins.forward (lane n)))) && (off d=?0) &&
 widthb f (p 1%nat) 1 && widthb f (p 8%nat) 1 && widthb f (p 9%nat) 1 &&
 widthb f (p 25%nat) 1 && widthb f (p 35%nat) 1 && widthb f (p 37%nat) 1 &&
 widthb f (early b) 32 && widthb f (arg a) 32 && widthb f (arg d) 32 &&
 g (u1 b) && g (u2 b) && g (u3 b) && g (u4 b) && g (u5 b) &&
 mux f (late b) (p 8%nat) (arg a) (arg d) &&
 mux f (p 36%nat) (p 8%nat) (r1 b) (u1 b) &&
 mux f (r1 b) (p 25%nat) (r2 b) (u2 b) &&
 mux f (r2 b) (p 35%nat) (result a) (u3 b) &&
 mux f (p 38%nat) (p 9%nat) (r4 b) (u4 b) &&
 mux f (r4 b) (p 37%nat) (result d) (u5 b).
Definition route f q n:=
 (id (pin q n 1%nat)=?id (PipelineWritePriority.tap q (lane n) 1)) &&
 widthb f (controller q n) 1 &&
 widthb f (pin q n 0%nat) 43 && widthb f (node_at q n) 32 &&
 drive f (node_at q n) 32 (VExprCond (op (controller q n)) (op (late (stage n)))
   (if Nat.eqb n 4 then RV.lit 32 0 else op (node_at q (S n)))).
Definition check f q:=(id (early (row q))=?id (node_at q 1)) &&
 forallb (fun n=>route f q n && test f PipelineLoadRawBypass.cached q n) (seq 1 4).
Lemma checked:let f:=ResultCheck.cache active in forallb (fun j=>check f (Z.of_nat j)) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
End PipelineLoadHeldEarlyPins.
