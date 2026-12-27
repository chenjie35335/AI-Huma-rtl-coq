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
From Huma Require Import HumaDutPipelineLoadHeldClear HumaDutPipelineLoadHeldBlock
 HumaDutPipelineLoadHeldWakeFinal HumaDutPipelineLoadHeldWakeRead HumaDutPipelineLoadHeldEarlyFinal
 HumaDutNpcDeepLdIqLsuPriority HumaDutNpcDeepLdIqLsuPick HumaDutNpcDeepLdWrite HumaDutExLoadQueue
 HumaDutNpcDeepLdMask HumaDutNpcDeepLdIqLsuDataGate.
From Huma Require Import HumaDutPipelineLoadNoTakeState.
From Huma Require Import HumaDutPipelineLoadHeldKind HumaDutPipelineLoadHeldMm.
From Huma Require Import HumaDutPipelineLoadHeldEntry HumaDutNpcDeepLdIqLsuTlCheck
 HumaDutPipelineLoadFwdStatus HumaDutPipelineLoadFwdRaw HumaDutPipelineLoadFwdCode HumaDutPipelineLoadFwdPlace
 HumaDutPipelineLoadUnique HumaDutPipelineLoadPending HumaDutNpcDeepLdIqLsuHasData HumaDutPipelineWriteDuplicate
 HumaDutPipelineWriteLaunch HumaDutPipelineLoadDirect HumaDutPipelineLoadNormalPort HumaDutPipelineLoadSelect
 HumaDutPipelineLoadOffsetData HumaDutPipelineWriteIndex HumaDutPipelineLoadRawPins HumaDutPipelineLoadHeldEarlyCode
 HumaDutNpcDeepLdIqLsuDirect HumaDutPipelineLoadBits.
From Huma Require Import HumaDutPipelineLoadLaunchSet HumaDutPipelineEpochWinner HumaDutPipelineWriteDcl
 HumaDutPipelineWriteRsMux HumaDutPipelineWriteRsPins HumaDutPipelineWriteL3 HumaDutPipelineLoadHeldPriority
 HumaDutPipelineWriteState.
Module PipelineLoadHeldPort.
Import NpcDeepLdEval NpcBankCheck ReadZero.
Definition rows:=[
[(L 358804 536 164);(L 358819 533 837);(L 358833 531 406);(L 358849 526 861)];
[(L 358357 536 163);(L 358372 533 836);(L 358385 531 405);(L 358399 526 860)];
[(L 357917 536 162);(L 357930 533 835);(L 357943 531 404);(L 357956 526 859)];
[(L 357507 536 161);(L 357521 533 834);(L 357534 531 403);(L 357549 526 858)];
[(L 357077 536 160);(L 357090 533 833);(L 357103 531 402);(L 357116 526 857)];
[(L 356660 536 159);(L 356673 533 832);(L 356686 531 401);(L 356699 526 856)];
[(L 356206 536 158);(L 356219 533 831);(L 356232 531 400);(L 356248 526 855)];
[(L 355754 536 157);(L 355768 533 830);(L 355782 531 399);(L 355797 526 854)];
[(L 355303 536 156);(L 355324 533 829);(L 355338 531 398);(L 355352 526 853)];
[(L 354853 536 155);(L 354867 533 828);(L 354883 531 397);(L 354897 526 852)];
[(L 354399 536 153);(L 354413 533 826);(L 354427 531 395);(L 354442 526 850)];
[(L 353982 536 152);(L 353995 533 825);(L 354008 531 394);(L 354021 526 849)];
[(L 353547 536 151);(L 353562 533 824);(L 353576 531 393);(L 353589 526 848)];
[(L 353142 536 150);(L 353157 533 823);(L 353170 531 392);(L 353183 526 847)];
[(L 352714 536 149);(L 352727 533 822);(L 352740 531 391);(L 352753 526 846)];
[(L 352291 536 148);(L 352306 533 821);(L 352322 531 390);(L 352337 526 845)];
[(L 351840 536 147);(L 351855 533 820);(L 351870 531 389);(L 351885 526 844)];
[(L 351394 536 146);(L 351408 533 819);(L 351423 531 388);(L 351438 526 843)];
[(L 350945 536 145);(L 350959 533 818);(L 350973 531 387);(L 350988 526 842)];
[(L 350486 536 144);(L 350500 533 817);(L 350514 531 386);(L 350529 526 841)];
[(L 350042 536 142);(L 350056 533 815);(L 350070 531 384);(L 350085 526 839)];
[(L 349592 536 141);(L 349605 533 814);(L 349618 531 383);(L 349631 526 838)];
[(L 349156 536 140);(L 349169 533 813);(L 349182 531 382);(L 349197 526 837)];
[(L 348748 536 139);(L 348761 533 812);(L 348774 531 381);(L 348789 526 836)];
[(L 348335 536 138);(L 348348 533 811);(L 348361 531 380);(L 348374 526 835)];
[(L 347932 536 137);(L 347947 533 810);(L 347961 531 379);(L 347975 526 834)];
[(L 347483 536 136);(L 347498 533 809);(L 347513 531 378);(L 347528 526 833)];
[(L 347028 536 135);(L 347043 533 808);(L 347056 531 377);(L 347069 526 832)];
[(L 346585 536 134);(L 346599 533 807);(L 346614 531 376);(L 346629 526 831)];
[(L 346125 536 133);(L 346140 533 806);(L 346154 531 375);(L 346168 526 830)];
[(L 345671 536 131);(L 345686 533 804);(L 345701 531 373);(L 345715 526 828)];
[(L 345223 536 130);(L 345236 533 803);(L 345249 531 372);(L 345262 526 827)];
[(L 344787 536 129);(L 344802 533 802);(L 344817 531 371);(L 344831 526 826)];
[(L 344372 536 128);(L 344386 533 801);(L 344399 531 370);(L 344412 526 825)];
[(L 343943 536 127);(L 343956 533 800);(L 343970 531 369);(L 343983 526 824)];
[(L 343542 536 126);(L 343555 533 799);(L 343568 531 368);(L 343582 526 823)];
[(L 343091 536 125);(L 343106 533 798);(L 343123 531 367);(L 343137 526 822)];
[(L 342663 536 124);(L 342678 533 797);(L 342692 531 366);(L 342708 526 821)];
[(L 342234 536 123);(L 342248 533 796);(L 342263 531 365);(L 342279 526 820)];
[(L 341776 536 122);(L 341790 533 795);(L 341804 531 364);(L 341819 526 819)];
[(L 341333 536 120);(L 341347 533 793);(L 341362 531 362);(L 341377 526 817)];
[(L 339835 536 119);(L 339996 533 792);(L 340159 531 361);(L 340319 526 816)];
[(L 334739 536 118);(L 334794 533 791);(L 334925 531 360);(L 335078 526 815)];
[(L 330000 536 115);(L 330156 533 788);(L 330300 531 357);(L 330448 526 812)];
[(L 324382 536 113);(L 324517 533 786);(L 324671 531 355);(L 324822 526 810)];
[(L 318854 536 112);(L 319001 533 785);(L 319146 531 354);(L 319291 526 809)];
[(L 313127 536 111);(L 313276 533 784);(L 313422 531 353);(L 313565 526 808)];
[(L 307448 536 110);(L 307591 533 783);(L 307736 531 352);(L 307881 526 807)];
[(L 302002 536 109);(L 302148 533 782);(L 302294 531 351);(L 302441 526 806)];
[(L 296599 536 108);(L 296744 533 781);(L 296891 531 350);(L 297037 526 805)];
[(L 291274 536 106);(L 291418 533 779);(L 291562 531 348);(L 291707 526 803)];
[(L 285813 536 105);(L 285956 533 778);(L 286108 531 347);(L 286263 526 802)];
[(L 281160 536 104);(L 281306 533 777);(L 281451 531 346);(L 281576 526 801)];
[(L 278381 536 103);(L 278523 533 776);(L 278661 531 345);(L 278802 526 800)];
[(L 273017 536 102);(L 273153 533 775);(L 273289 531 344);(L 273395 526 799)];
[(L 358867 536 165);(L 359005 533 838);(L 359066 531 407);(L 359201 526 862)];
[(L 354441 536 154);(L 354595 533 827);(L 354691 531 396);(L 354791 526 851)];
[(L 350016 536 143);(L 350171 533 816);(L 350312 531 385);(L 350366 526 840)];
[(L 345606 536 132);(L 345743 533 805);(L 345893 531 374);(L 345991 526 829)];
[(L 341229 536 121);(L 341326 533 794);(L 341479 531 363);(L 341615 526 818)];
[(L 290574 536 107);(L 292010 533 780);(L 293460 531 349);(L 294858 526 804)];
[(L 283685 536 114);(L 297843 533 787);(L 312128 531 356);(L 326292 526 811)];
[(L 334898 536 117);(L 334913 533 790);(L 334928 531 359);(L 334942 526 814)];
[(L 334440 536 116);(L 334454 533 789);(L 334470 531 358);(L 334488 526 813)]].
Definition pages:=[526; 531; 533; 536]%nat.
Definition ok q i:=nth (17-i) (nth (Z.to_nat q) rows []) (L 0 0 0).
Definition replay:=PipelineWriteL3.sel.
Definition mask:=Eval vm_compute in map (fun n=>existsb (Nat.eqb n) pages) (seq 0 857).
Definition stage f q i:=drive f (ok q i) 1 (PipelineWriteRsPins.muxed q i ok 1 (op (replay i))).
Definition row f q:=(id (ok q 17)=?id (NpcDeepLdWires.wires q 50%nat)) && forallb (stage f q) (seq 14 4).
Lemma checked:let f:=ResultCheck.cache mask in forallb (fun n=>row f (Z.of_nat n)) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma verified q:0<=q<64 ->
 id (ok q 17)=id (NpcDeepLdWires.wires q 50%nat) /\ forall i,(14<=i<18)%nat ->
 drives (ok q i) 1 (PipelineWriteRsPins.muxed q i ok 1 (op (replay i))).
Proof.
 intro Q. pose proof checked as V. cbv zeta in V. rewrite forallb_forall in V.
 specialize (V (Z.to_nat q) ltac:(apply in_seq;lia)). rewrite Z2Nat.id in V by lia.
 unfold row in V. rewrite andb_true_iff,Z.eqb_eq in V. destruct V as [A B]. split;[exact A|].
 intros i I. exact (drive_ok _ _ _ _ (proj1 (forallb_forall _ _) B i ltac:(apply in_seq;lia))).
Qed.
Local Opaque ok.
Lemma picked d st q i l:observed d st -> 0<=q<64 -> (14<=l<=i /\ i<18)%nat ->
 PipelineLoadSelect.selected st q l ->
 word st (id (ok q i))=word st (NpcDeepLdIqLsuHasData.selected l).
Proof.
 intros H Q. induction i as [|i IH];[lia|]. intros T Sel.
 pose proof (proj2 (verified _ Q)) as D.
 assert (I:(14<=S i<18)%nat) by lia.
 destruct (PipelineWriteL3.verify _ I) as (_&_&_&_&_&_&V&_).
 rewrite (PipelineWriteRsMux.sample _ _ _ H Q (S i) ok 1 (op (replay (S i))) _ I ltac:(lia)
   (PhysicalPc.get _ _ H _ _ _ _ V)
   ltac:(intros m M;exact (width_of _ _ _ (D m M))) (D _ I)).
 destruct (Nat.eq_dec l (S i)) as [->|M].
 - rewrite (proj1 (proj2 Sel)). reflexivity.
 - rewrite (proj2 (proj2 Sel) (S i) ltac:(lia)),(proj2 (Nat.eqb_neq (S i) 14) ltac:(lia)).
   replace (S i-1)%nat with i by lia. exact (IH ltac:(lia) Sel).
Qed.
End PipelineLoadHeldPort.
