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
From Huma Require Import HumaDutStateNextFresh HumaDutStateNextInput HumaDutRobMask HumaDutExMulMask.
From Huma Require Import HumaDutStateNextGrant HumaDutWbRobMask.
From Huma Require Import HumaDutStateNextMuxTree HumaDutStateNextOnehot HumaDutStateNextMerge
 HumaDutStateNextMap HumaDutTrapLogic HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutStateNextPriority HumaDutStateNextChoose HumaDutMoveTree.
From Huma Require Import HumaDutSpecMap HumaDutSpecCache.
Import StateNextMap.
Definition spec_rows4:=[Path 12 256570 [(L 211346 2%nat 273%nat);(L 211348 2%nat 483%nat);(L 211350 2%nat 699%nat);(L 211352 2%nat 921%nat);(L 211354 2%nat 1149%nat);(L 211357 2%nat 1383%nat);(L 211359 3%nat 223%nat);(L 211361 3%nat 469%nat)] [(L 211347 534%nat 349%nat);(L 211349 535%nat 15%nat);(L 211351 535%nat 49%nat);(L 211353 535%nat 83%nat);(L 211356 535%nat 117%nat);(L 211358 535%nat 151%nat);(L 211360 535%nat 185%nat);(L 211362 535%nat 219%nat)]
  (L 211363 538%nat 47%nat) (L 211364 539%nat 639%nat) (L 211365 541%nat 17%nat) (L 211366 538%nat 48%nat)
  [(L 211368 551%nat 32%nat);(L 211369 551%nat 33%nat);(L 211371 551%nat 34%nat);(L 211373 551%nat 35%nat);(L 211375 551%nat 36%nat);(L 211377 551%nat 37%nat);(L 211379 551%nat 38%nat);(L 211381 551%nat 39%nat)] [(L 211370 564%nat 1063%nat);(L 211372 568%nat 461%nat);(L 211374 570%nat 578%nat);(L 211376 573%nat 353%nat);(L 211378 575%nat 273%nat);(L 211380 577%nat 474%nat);(L 211382 579%nat 888%nat)] (L 211384 585%nat 114%nat);
Path 13 256571 [(L 211385 2%nat 274%nat);(L 211387 2%nat 484%nat);(L 211389 2%nat 700%nat);(L 211391 2%nat 922%nat);(L 211394 2%nat 1150%nat);(L 211396 2%nat 1384%nat);(L 211398 3%nat 224%nat);(L 211400 3%nat 470%nat)] [(L 211386 534%nat 350%nat);(L 211388 535%nat 16%nat);(L 211390 535%nat 50%nat);(L 211392 535%nat 84%nat);(L 211395 535%nat 118%nat);(L 211397 535%nat 152%nat);(L 211399 535%nat 186%nat);(L 211401 535%nat 220%nat)]
  (L 211402 538%nat 49%nat) (L 211403 539%nat 640%nat) (L 211404 541%nat 18%nat) (L 211405 538%nat 50%nat)
  [(L 211407 551%nat 40%nat);(L 211408 551%nat 41%nat);(L 211410 551%nat 42%nat);(L 211412 551%nat 43%nat);(L 211414 551%nat 44%nat);(L 211416 551%nat 45%nat);(L 211418 551%nat 46%nat);(L 211420 551%nat 47%nat)] [(L 211409 564%nat 1064%nat);(L 211411 568%nat 462%nat);(L 211413 570%nat 579%nat);(L 211415 573%nat 354%nat);(L 211417 575%nat 274%nat);(L 211419 577%nat 475%nat);(L 211422 579%nat 889%nat)] (L 211423 585%nat 115%nat);
Path 14 256572 [(L 211424 2%nat 275%nat);(L 211426 2%nat 485%nat);(L 211428 2%nat 701%nat);(L 211431 2%nat 923%nat);(L 211433 2%nat 1151%nat);(L 211435 2%nat 1385%nat);(L 211437 3%nat 225%nat);(L 211439 3%nat 471%nat)] [(L 211425 534%nat 351%nat);(L 211427 535%nat 17%nat);(L 211429 535%nat 51%nat);(L 211432 535%nat 85%nat);(L 211434 535%nat 119%nat);(L 211436 535%nat 153%nat);(L 211438 535%nat 187%nat);(L 211440 535%nat 221%nat)]
  (L 211441 538%nat 51%nat) (L 211442 539%nat 641%nat) (L 211444 541%nat 19%nat) (L 211445 538%nat 52%nat)
  [(L 211446 551%nat 48%nat);(L 211447 551%nat 49%nat);(L 211449 551%nat 50%nat);(L 211451 551%nat 51%nat);(L 211453 551%nat 52%nat);(L 211455 551%nat 53%nat);(L 211457 551%nat 54%nat);(L 211460 551%nat 55%nat)] [(L 211448 564%nat 1065%nat);(L 211450 568%nat 463%nat);(L 211452 570%nat 580%nat);(L 211454 573%nat 355%nat);(L 211456 575%nat 275%nat);(L 211459 577%nat 476%nat);(L 211461 579%nat 890%nat)] (L 211462 585%nat 116%nat)].
Lemma spec_cert4:Forall (fun p=>SpecMap.trace (fst p) (snd p)) (combine (seq 12 3) spec_rows4).
Proof. apply (SpecCache.rows [2;3;534;535;538;539;541;551;564;568;570;573;575;577;579;585]%nat). do 3 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]). constructor. Qed.
