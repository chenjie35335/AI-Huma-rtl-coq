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
From Huma Require Import HumaDutMoveTree.
Import StateNextMuxTree.
Definition move_tree7:=(Join (L 204798 268%nat 364%nat) (Join (L 204796 268%nat 4%nat) (Join (L 204794 267%nat 571%nat) (Join (L 204792 254%nat 109%nat) (Join (L 204790 250%nat 1021%nat) (Join (L 204787 250%nat 70%nat) (Join (L 204785 247%nat 95%nat) (Join (L 204783 222%nat 206%nat) (Join (L 204781 218%nat 223%nat) (Join (L 204779 198%nat 356%nat) (Join (L 204777 197%nat 282%nat) (Join (L 204775 196%nat 386%nat) (Join (L 204773 195%nat 17%nat) (Join (L 204771 193%nat 22%nat) (Join (L 204769 190%nat 532%nat) (Join (L 204766 168%nat 219%nat) (Join (L 204764 163%nat 198%nat) (Join (L 204762 162%nat 70%nat) (Join (L 204760 161%nat 119%nat) (Join (L 204758 160%nat 73%nat) (Join (L 204755 156%nat 1000%nat) (Join (L 204753 134%nat 247%nat) (Join (L 204751 132%nat 828%nat) (Join (L 204749 130%nat 570%nat) (Join (L 204747 129%nat 142%nat) (Join (L 204744 123%nat 694%nat) (Join (L 204742 120%nat 438%nat) (Join (L 204740 117%nat 693%nat) (Join (L 204738 114%nat 73%nat) (Join (L 204736 107%nat 393%nat) (Join (L 204733 103%nat 163%nat) (Join (L 204731 67%nat 572%nat) (Leaf (L 204729 21%nat 3%nat) (L 204695 3%nat 505%nat) 0) (Leaf (L 204730 21%nat 4%nat) (L 204696 3%nat 506%nat) 1)) (Leaf (L 204732 21%nat 5%nat) (L 204697 3%nat 507%nat) 2)) (Leaf (L 204734 21%nat 6%nat) (L 204698 3%nat 508%nat) 3)) (Leaf (L 204737 21%nat 7%nat) (L 204699 3%nat 509%nat) 4)) (Leaf (L 204739 21%nat 8%nat) (L 204700 3%nat 510%nat) 5)) (Leaf (L 204741 21%nat 9%nat) (L 204701 3%nat 511%nat) 6)) (Leaf (L 204743 21%nat 10%nat) (L 204702 3%nat 512%nat) 7)) (Leaf (L 204745 21%nat 11%nat) (L 204703 3%nat 513%nat) 8)) (Leaf (L 204748 21%nat 12%nat) (L 204704 3%nat 514%nat) 9)) (Leaf (L 204750 21%nat 13%nat) (L 204705 3%nat 515%nat) 10)) (Leaf (L 204752 21%nat 14%nat) (L 204706 3%nat 516%nat) 11)) (Leaf (L 204754 21%nat 15%nat) (L 204707 3%nat 517%nat) 12)) (Leaf (L 204756 21%nat 16%nat) (L 204708 3%nat 518%nat) 13)) (Leaf (L 204759 21%nat 17%nat) (L 204709 3%nat 519%nat) 14)) (Leaf (L 204761 21%nat 18%nat) (L 204710 3%nat 520%nat) 15)) (Leaf (L 204763 21%nat 19%nat) (L 204711 3%nat 521%nat) 16)) (Leaf (L 204765 21%nat 20%nat) (L 204712 3%nat 522%nat) 17)) (Leaf (L 204767 21%nat 21%nat) (L 204713 3%nat 523%nat) 18)) (Leaf (L 204770 21%nat 22%nat) (L 204714 3%nat 524%nat) 19)) (Leaf (L 204772 21%nat 23%nat) (L 204715 3%nat 525%nat) 20)) (Leaf (L 204774 21%nat 24%nat) (L 204716 3%nat 526%nat) 21)) (Leaf (L 204776 21%nat 25%nat) (L 204717 3%nat 527%nat) 22)) (Leaf (L 204778 21%nat 26%nat) (L 204718 3%nat 528%nat) 23)) (Leaf (L 204780 21%nat 27%nat) (L 204719 3%nat 529%nat) 24)) (Leaf (L 204782 21%nat 28%nat) (L 204720 3%nat 530%nat) 25)) (Leaf (L 204784 21%nat 29%nat) (L 204721 3%nat 531%nat) 26)) (Leaf (L 204786 21%nat 30%nat) (L 204722 3%nat 532%nat) 27)) (Leaf (L 204788 21%nat 31%nat) (L 204723 3%nat 533%nat) 28)) (Leaf (L 204791 21%nat 32%nat) (L 204724 3%nat 534%nat) 29)) (Leaf (L 204793 21%nat 33%nat) (L 204725 3%nat 535%nat) 30)) (Leaf (L 204795 21%nat 34%nat) (L 204726 3%nat 536%nat) 31)) (Leaf (L 204797 21%nat 35%nat) (L 204728 3%nat 537%nat) 32)).
Lemma move_wired7:MoveTree.cert 7 move_tree7.
Proof.
 split;[reflexivity|]. split;[vm_compute;auto|]. split;[reflexivity|].
 apply (MoveTree.restore MoveTree.pages). vm_compute;repeat constructor;discriminate.
Qed.
