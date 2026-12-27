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
Definition spec_rows6:=[Path 18 256576 [(L 211581 2%nat 279%nat);(L 211584 2%nat 489%nat);(L 211586 2%nat 705%nat);(L 211588 2%nat 927%nat);(L 211590 2%nat 1155%nat);(L 211592 2%nat 1389%nat);(L 211594 3%nat 229%nat);(L 211597 3%nat 475%nat)] [(L 211583 534%nat 355%nat);(L 211585 535%nat 21%nat);(L 211587 535%nat 55%nat);(L 211589 535%nat 89%nat);(L 211591 535%nat 123%nat);(L 211593 535%nat 157%nat);(L 211595 535%nat 191%nat);(L 211598 535%nat 225%nat)]
  (L 211599 538%nat 59%nat) (L 211600 539%nat 645%nat) (L 211601 541%nat 23%nat) (L 211602 538%nat 60%nat)
  [(L 211603 551%nat 80%nat);(L 211604 551%nat 81%nat);(L 211606 551%nat 82%nat);(L 211608 551%nat 83%nat);(L 211610 551%nat 84%nat);(L 211612 551%nat 85%nat);(L 211614 551%nat 86%nat);(L 211616 551%nat 87%nat)] [(L 211605 564%nat 1069%nat);(L 211607 568%nat 467%nat);(L 211609 570%nat 584%nat);(L 211611 573%nat 359%nat);(L 211613 575%nat 279%nat);(L 211615 577%nat 480%nat);(L 211617 579%nat 894%nat)] (L 211618 585%nat 120%nat);
Path 19 256577 [(L 211621 2%nat 280%nat);(L 211623 2%nat 490%nat);(L 211625 2%nat 706%nat);(L 211627 2%nat 928%nat);(L 211629 2%nat 1156%nat);(L 211631 2%nat 1390%nat);(L 211633 3%nat 230%nat);(L 211635 3%nat 476%nat)] [(L 211622 534%nat 356%nat);(L 211624 535%nat 22%nat);(L 211626 535%nat 56%nat);(L 211628 535%nat 90%nat);(L 211630 535%nat 124%nat);(L 211632 535%nat 158%nat);(L 211634 535%nat 192%nat);(L 211636 535%nat 226%nat)]
  (L 211637 538%nat 61%nat) (L 211638 539%nat 646%nat) (L 211640 541%nat 24%nat) (L 211641 538%nat 62%nat)
  [(L 211642 551%nat 88%nat);(L 211643 551%nat 89%nat);(L 211645 551%nat 90%nat);(L 211647 551%nat 91%nat);(L 211649 551%nat 92%nat);(L 211651 551%nat 93%nat);(L 211653 551%nat 94%nat);(L 211656 551%nat 95%nat)] [(L 211644 564%nat 1070%nat);(L 211646 568%nat 468%nat);(L 211648 570%nat 585%nat);(L 211650 573%nat 360%nat);(L 211652 575%nat 280%nat);(L 211655 577%nat 481%nat);(L 211657 579%nat 895%nat)] (L 211658 585%nat 121%nat);
Path 20 256579 [(L 211659 2%nat 281%nat);(L 211661 2%nat 491%nat);(L 211663 2%nat 707%nat);(L 211666 2%nat 929%nat);(L 211668 2%nat 1157%nat);(L 211670 2%nat 1391%nat);(L 211672 3%nat 231%nat);(L 211674 3%nat 477%nat)] [(L 211660 534%nat 357%nat);(L 211662 535%nat 23%nat);(L 211665 535%nat 57%nat);(L 211667 535%nat 91%nat);(L 211669 535%nat 125%nat);(L 211671 535%nat 159%nat);(L 211673 535%nat 193%nat);(L 211675 535%nat 227%nat)]
  (L 211677 538%nat 63%nat) (L 211678 539%nat 647%nat) (L 211679 541%nat 25%nat) (L 211680 538%nat 64%nat)
  [(L 211681 551%nat 96%nat);(L 211683 551%nat 97%nat);(L 211685 551%nat 98%nat);(L 211687 551%nat 99%nat);(L 211689 551%nat 100%nat);(L 211691 551%nat 101%nat);(L 211694 551%nat 102%nat);(L 211696 551%nat 103%nat)] [(L 211684 564%nat 1071%nat);(L 211686 568%nat 469%nat);(L 211688 570%nat 586%nat);(L 211690 573%nat 361%nat);(L 211693 575%nat 281%nat);(L 211695 577%nat 482%nat);(L 211697 579%nat 896%nat)] (L 211698 585%nat 122%nat)].
Lemma spec_cert6:Forall (fun p=>SpecMap.trace (fst p) (snd p)) (combine (seq 18 3) spec_rows6).
Proof. apply (SpecCache.rows [2;3;534;535;538;539;541;551;564;568;570;573;575;577;579;585]%nat). do 3 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]). constructor. Qed.
