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
Definition spec_rows5:=[Path 15 256573 [(L 211463 2%nat 276%nat);(L 211465 2%nat 486%nat);(L 211467 2%nat 702%nat);(L 211470 2%nat 924%nat);(L 211472 2%nat 1152%nat);(L 211474 2%nat 1386%nat);(L 211476 3%nat 226%nat);(L 211478 3%nat 472%nat)] [(L 211464 534%nat 352%nat);(L 211466 535%nat 18%nat);(L 211469 535%nat 52%nat);(L 211471 535%nat 86%nat);(L 211473 535%nat 120%nat);(L 211475 535%nat 154%nat);(L 211477 535%nat 188%nat);(L 211479 535%nat 222%nat)]
  (L 211481 538%nat 53%nat) (L 211482 539%nat 642%nat) (L 211483 541%nat 20%nat) (L 211484 538%nat 54%nat)
  [(L 211485 551%nat 56%nat);(L 211486 551%nat 57%nat);(L 211488 551%nat 58%nat);(L 211490 551%nat 59%nat);(L 211492 551%nat 60%nat);(L 211494 551%nat 61%nat);(L 211497 551%nat 62%nat);(L 211499 551%nat 63%nat)] [(L 211487 564%nat 1066%nat);(L 211489 568%nat 464%nat);(L 211491 570%nat 581%nat);(L 211493 573%nat 356%nat);(L 211496 575%nat 276%nat);(L 211498 577%nat 477%nat);(L 211500 579%nat 891%nat)] (L 211501 585%nat 117%nat);
Path 16 256574 [(L 211502 2%nat 277%nat);(L 211504 2%nat 487%nat);(L 211507 2%nat 703%nat);(L 211509 2%nat 925%nat);(L 211511 2%nat 1153%nat);(L 211513 2%nat 1387%nat);(L 211515 3%nat 227%nat);(L 211517 3%nat 473%nat)] [(L 211503 534%nat 353%nat);(L 211505 535%nat 19%nat);(L 211508 535%nat 53%nat);(L 211510 535%nat 87%nat);(L 211512 535%nat 121%nat);(L 211514 535%nat 155%nat);(L 211516 535%nat 189%nat);(L 211518 535%nat 223%nat)]
  (L 211520 538%nat 55%nat) (L 211521 539%nat 643%nat) (L 211522 541%nat 21%nat) (L 211523 538%nat 56%nat)
  [(L 211524 551%nat 64%nat);(L 211525 551%nat 65%nat);(L 211527 551%nat 66%nat);(L 211529 551%nat 67%nat);(L 211531 551%nat 68%nat);(L 211534 551%nat 69%nat);(L 211536 551%nat 70%nat);(L 211538 551%nat 71%nat)] [(L 211526 564%nat 1067%nat);(L 211528 568%nat 465%nat);(L 211530 570%nat 582%nat);(L 211533 573%nat 357%nat);(L 211535 575%nat 277%nat);(L 211537 577%nat 478%nat);(L 211539 579%nat 892%nat)] (L 211540 585%nat 118%nat);
Path 17 256575 [(L 211541 2%nat 278%nat);(L 211544 2%nat 488%nat);(L 211546 2%nat 704%nat);(L 211548 2%nat 926%nat);(L 211550 2%nat 1154%nat);(L 211552 2%nat 1388%nat);(L 211554 3%nat 228%nat);(L 211556 3%nat 474%nat)] [(L 211542 534%nat 354%nat);(L 211545 535%nat 20%nat);(L 211547 535%nat 54%nat);(L 211549 535%nat 88%nat);(L 211551 535%nat 122%nat);(L 211553 535%nat 156%nat);(L 211555 535%nat 190%nat);(L 211557 535%nat 224%nat)]
  (L 211560 538%nat 57%nat) (L 211561 539%nat 644%nat) (L 211562 541%nat 22%nat) (L 211563 538%nat 58%nat)
  [(L 211564 551%nat 72%nat);(L 211565 551%nat 73%nat);(L 211567 551%nat 74%nat);(L 211569 551%nat 75%nat);(L 211572 551%nat 76%nat);(L 211574 551%nat 77%nat);(L 211576 551%nat 78%nat);(L 211578 551%nat 79%nat)] [(L 211566 564%nat 1068%nat);(L 211568 568%nat 466%nat);(L 211571 570%nat 583%nat);(L 211573 573%nat 358%nat);(L 211575 575%nat 278%nat);(L 211577 577%nat 479%nat);(L 211579 579%nat 893%nat)] (L 211580 585%nat 119%nat)].
Lemma spec_cert5:Forall (fun p=>SpecMap.trace (fst p) (snd p)) (combine (seq 15 3) spec_rows5).
Proof. apply (SpecCache.rows [2;3;534;535;538;539;541;551;564;568;570;573;575;577;579;585]%nat). do 3 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]). constructor. Qed.
