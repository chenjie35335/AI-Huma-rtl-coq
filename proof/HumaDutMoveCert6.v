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
Definition move_tree6:=(Join (L 204694 268%nat 362%nat) (Join (L 204692 268%nat 2%nat) (Join (L 204690 267%nat 569%nat) (Join (L 204688 254%nat 107%nat) (Join (L 204686 250%nat 1019%nat) (Join (L 204684 250%nat 68%nat) (Join (L 204682 247%nat 93%nat) (Join (L 204680 222%nat 204%nat) (Join (L 204678 218%nat 221%nat) (Join (L 204676 198%nat 354%nat) (Join (L 204674 197%nat 280%nat) (Join (L 204672 196%nat 384%nat) (Join (L 204670 195%nat 15%nat) (Join (L 204668 193%nat 20%nat) (Join (L 204666 190%nat 530%nat) (Join (L 204664 168%nat 217%nat) (Join (L 204662 163%nat 196%nat) (Join (L 204660 162%nat 68%nat) (Join (L 204658 161%nat 117%nat) (Join (L 204656 160%nat 71%nat) (Join (L 204654 156%nat 998%nat) (Join (L 204652 134%nat 245%nat) (Join (L 204650 132%nat 824%nat) (Join (L 204648 130%nat 566%nat) (Join (L 204646 129%nat 138%nat) (Join (L 204644 123%nat 690%nat) (Join (L 204642 120%nat 431%nat) (Join (L 204640 117%nat 683%nat) (Join (L 204638 114%nat 64%nat) (Join (L 204636 107%nat 374%nat) (Join (L 204634 103%nat 142%nat) (Join (L 204631 67%nat 552%nat) (Leaf (L 204629 20%nat 96%nat) (L 204594 3%nat 257%nat) 0) (Leaf (L 204630 20%nat 97%nat) (L 204595 3%nat 258%nat) 1)) (Leaf (L 204633 20%nat 98%nat) (L 204596 3%nat 259%nat) 2)) (Leaf (L 204635 20%nat 99%nat) (L 204597 3%nat 260%nat) 3)) (Leaf (L 204637 20%nat 100%nat) (L 204598 3%nat 261%nat) 4)) (Leaf (L 204639 20%nat 101%nat) (L 204599 3%nat 262%nat) 5)) (Leaf (L 204641 20%nat 102%nat) (L 204601 3%nat 263%nat) 6)) (Leaf (L 204643 20%nat 103%nat) (L 204602 3%nat 264%nat) 7)) (Leaf (L 204645 20%nat 104%nat) (L 204603 3%nat 265%nat) 8)) (Leaf (L 204647 20%nat 105%nat) (L 204604 3%nat 266%nat) 9)) (Leaf (L 204649 20%nat 106%nat) (L 204605 3%nat 267%nat) 10)) (Leaf (L 204651 20%nat 107%nat) (L 204607 3%nat 268%nat) 11)) (Leaf (L 204653 20%nat 108%nat) (L 204608 3%nat 269%nat) 12)) (Leaf (L 204655 20%nat 109%nat) (L 204609 3%nat 270%nat) 13)) (Leaf (L 204657 20%nat 110%nat) (L 204610 3%nat 271%nat) 14)) (Leaf (L 204659 20%nat 111%nat) (L 204611 3%nat 272%nat) 15)) (Leaf (L 204661 20%nat 112%nat) (L 204612 3%nat 273%nat) 16)) (Leaf (L 204663 20%nat 113%nat) (L 204613 3%nat 274%nat) 17)) (Leaf (L 204665 20%nat 114%nat) (L 204614 3%nat 275%nat) 18)) (Leaf (L 204667 20%nat 115%nat) (L 204615 3%nat 276%nat) 19)) (Leaf (L 204669 20%nat 116%nat) (L 204616 3%nat 277%nat) 20)) (Leaf (L 204671 20%nat 117%nat) (L 204617 3%nat 278%nat) 21)) (Leaf (L 204673 20%nat 118%nat) (L 204618 3%nat 279%nat) 22)) (Leaf (L 204675 20%nat 119%nat) (L 204619 3%nat 280%nat) 23)) (Leaf (L 204677 20%nat 120%nat) (L 204620 3%nat 281%nat) 24)) (Leaf (L 204679 20%nat 121%nat) (L 204621 3%nat 282%nat) 25)) (Leaf (L 204681 20%nat 122%nat) (L 204622 3%nat 283%nat) 26)) (Leaf (L 204683 20%nat 123%nat) (L 204623 3%nat 284%nat) 27)) (Leaf (L 204685 20%nat 124%nat) (L 204624 3%nat 285%nat) 28)) (Leaf (L 204687 20%nat 125%nat) (L 204625 3%nat 286%nat) 29)) (Leaf (L 204689 20%nat 126%nat) (L 204626 3%nat 287%nat) 30)) (Leaf (L 204691 20%nat 127%nat) (L 204627 3%nat 288%nat) 31)) (Leaf (L 204693 20%nat 128%nat) (L 204628 3%nat 289%nat) 32)).
Lemma move_wired6:MoveTree.cert 6 move_tree6.
Proof.
 split;[reflexivity|]. split;[vm_compute;auto|]. split;[reflexivity|].
 apply (MoveTree.restore MoveTree.pages). vm_compute;repeat constructor;discriminate.
Qed.
