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
Definition spec_rows7:=[Path 21 256580 [(L 211699 2%nat 282%nat);(L 211701 2%nat 492%nat);(L 211704 2%nat 708%nat);(L 211706 2%nat 930%nat);(L 211708 2%nat 1158%nat);(L 211710 2%nat 1392%nat);(L 211712 3%nat 232%nat);(L 211714 3%nat 478%nat)] [(L 211700 534%nat 358%nat);(L 211702 535%nat 24%nat);(L 211705 535%nat 58%nat);(L 211707 535%nat 92%nat);(L 211709 535%nat 126%nat);(L 211711 535%nat 160%nat);(L 211713 535%nat 194%nat);(L 211715 535%nat 228%nat)]
  (L 211717 538%nat 65%nat) (L 211718 539%nat 648%nat) (L 211719 541%nat 26%nat) (L 211720 538%nat 66%nat)
  [(L 211721 551%nat 104%nat);(L 211722 551%nat 105%nat);(L 211724 551%nat 106%nat);(L 211726 551%nat 107%nat);(L 211728 551%nat 108%nat);(L 211731 551%nat 109%nat);(L 211733 551%nat 110%nat);(L 211735 551%nat 111%nat)] [(L 211723 564%nat 1072%nat);(L 211725 568%nat 470%nat);(L 211727 570%nat 587%nat);(L 211730 573%nat 362%nat);(L 211732 575%nat 282%nat);(L 211734 577%nat 483%nat);(L 211736 579%nat 897%nat)] (L 211737 585%nat 123%nat);
Path 22 256581 [(L 211738 2%nat 283%nat);(L 211741 2%nat 493%nat);(L 211743 2%nat 709%nat);(L 211745 2%nat 931%nat);(L 211747 2%nat 1159%nat);(L 211749 2%nat 1393%nat);(L 211751 3%nat 233%nat);(L 211753 3%nat 479%nat)] [(L 211739 534%nat 359%nat);(L 211742 535%nat 25%nat);(L 211744 535%nat 59%nat);(L 211746 535%nat 93%nat);(L 211748 535%nat 127%nat);(L 211750 535%nat 161%nat);(L 211752 535%nat 195%nat);(L 211754 535%nat 229%nat)]
  (L 211756 538%nat 67%nat) (L 211757 539%nat 649%nat) (L 211758 541%nat 27%nat) (L 211759 538%nat 68%nat)
  [(L 211760 551%nat 112%nat);(L 211761 551%nat 113%nat);(L 211763 551%nat 114%nat);(L 211765 551%nat 115%nat);(L 211768 551%nat 116%nat);(L 211770 551%nat 117%nat);(L 211772 551%nat 118%nat);(L 211774 551%nat 119%nat)] [(L 211762 564%nat 1073%nat);(L 211764 568%nat 471%nat);(L 211767 570%nat 588%nat);(L 211769 573%nat 363%nat);(L 211771 575%nat 283%nat);(L 211773 577%nat 484%nat);(L 211775 579%nat 898%nat)] (L 211776 585%nat 124%nat);
Path 23 256582 [(L 211777 2%nat 284%nat);(L 211780 2%nat 494%nat);(L 211782 2%nat 710%nat);(L 211784 2%nat 932%nat);(L 211786 2%nat 1160%nat);(L 211788 2%nat 1394%nat);(L 211790 3%nat 234%nat);(L 211792 3%nat 480%nat)] [(L 211779 534%nat 360%nat);(L 211781 535%nat 26%nat);(L 211783 535%nat 60%nat);(L 211785 535%nat 94%nat);(L 211787 535%nat 128%nat);(L 211789 535%nat 162%nat);(L 211791 535%nat 196%nat);(L 211793 535%nat 230%nat)]
  (L 211794 538%nat 69%nat) (L 211795 539%nat 650%nat) (L 211796 541%nat 28%nat) (L 211797 538%nat 70%nat)
  [(L 211798 551%nat 120%nat);(L 211799 551%nat 121%nat);(L 211801 551%nat 122%nat);(L 211804 551%nat 123%nat);(L 211806 551%nat 124%nat);(L 211808 551%nat 125%nat);(L 211810 551%nat 126%nat);(L 211812 551%nat 127%nat)] [(L 211800 564%nat 1074%nat);(L 211803 568%nat 472%nat);(L 211805 570%nat 589%nat);(L 211807 573%nat 364%nat);(L 211809 575%nat 284%nat);(L 211811 577%nat 485%nat);(L 211813 579%nat 899%nat)] (L 211814 585%nat 125%nat)].
Lemma spec_cert7:Forall (fun p=>SpecMap.trace (fst p) (snd p)) (combine (seq 21 3) spec_rows7).
Proof. apply (SpecCache.rows [2;3;534;535;538;539;541;551;564;568;570;573;575;577;579;585]%nat). do 3 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]). constructor. Qed.
