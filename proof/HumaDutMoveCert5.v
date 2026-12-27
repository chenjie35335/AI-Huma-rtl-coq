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
Definition move_tree5:=(Join (L 204593 268%nat 360%nat) (Join (L 204591 268%nat 0%nat) (Join (L 204589 267%nat 567%nat) (Join (L 204586 254%nat 105%nat) (Join (L 204584 250%nat 1017%nat) (Join (L 204582 250%nat 66%nat) (Join (L 204580 247%nat 91%nat) (Join (L 204578 222%nat 202%nat) (Join (L 204576 218%nat 219%nat) (Join (L 204574 198%nat 352%nat) (Join (L 204572 197%nat 278%nat) (Join (L 204570 196%nat 382%nat) (Join (L 204568 195%nat 13%nat) (Join (L 204565 193%nat 18%nat) (Join (L 204563 190%nat 528%nat) (Join (L 204561 168%nat 215%nat) (Join (L 204559 163%nat 194%nat) (Join (L 204557 162%nat 66%nat) (Join (L 204555 161%nat 115%nat) (Join (L 204553 160%nat 69%nat) (Join (L 204551 156%nat 996%nat) (Join (L 204549 134%nat 243%nat) (Join (L 204547 132%nat 820%nat) (Join (L 204545 130%nat 562%nat) (Join (L 204543 129%nat 134%nat) (Join (L 204541 123%nat 683%nat) (Join (L 204539 120%nat 421%nat) (Join (L 204537 117%nat 673%nat) (Join (L 204535 114%nat 55%nat) (Join (L 204533 107%nat 352%nat) (Join (L 204531 103%nat 118%nat) (Join (L 204529 67%nat 532%nat) (Leaf (L 204527 19%nat 189%nat) (L 204491 3%nat 15%nat) 0) (Leaf (L 204528 19%nat 190%nat) (L 204492 3%nat 16%nat) 1)) (Leaf (L 204530 19%nat 191%nat) (L 204493 3%nat 17%nat) 2)) (Leaf (L 204532 19%nat 192%nat) (L 204494 3%nat 18%nat) 3)) (Leaf (L 204534 19%nat 193%nat) (L 204495 3%nat 19%nat) 4)) (Leaf (L 204536 19%nat 194%nat) (L 204496 3%nat 20%nat) 5)) (Leaf (L 204538 19%nat 195%nat) (L 204497 3%nat 21%nat) 6)) (Leaf (L 204540 19%nat 196%nat) (L 204498 3%nat 22%nat) 7)) (Leaf (L 204542 19%nat 197%nat) (L 204499 3%nat 23%nat) 8)) (Leaf (L 204544 19%nat 198%nat) (L 204501 3%nat 24%nat) 9)) (Leaf (L 204546 19%nat 199%nat) (L 204502 3%nat 25%nat) 10)) (Leaf (L 204548 19%nat 200%nat) (L 204503 3%nat 26%nat) 11)) (Leaf (L 204550 20%nat 0%nat) (L 204504 3%nat 27%nat) 12)) (Leaf (L 204552 20%nat 1%nat) (L 204505 3%nat 28%nat) 13)) (Leaf (L 204554 20%nat 2%nat) (L 204506 3%nat 29%nat) 14)) (Leaf (L 204556 20%nat 3%nat) (L 204507 3%nat 30%nat) 15)) (Leaf (L 204558 20%nat 4%nat) (L 204508 3%nat 31%nat) 16)) (Leaf (L 204560 20%nat 5%nat) (L 204509 3%nat 32%nat) 17)) (Leaf (L 204562 20%nat 6%nat) (L 204510 3%nat 33%nat) 18)) (Leaf (L 204564 20%nat 7%nat) (L 204512 3%nat 34%nat) 19)) (Leaf (L 204566 20%nat 8%nat) (L 204513 3%nat 35%nat) 20)) (Leaf (L 204569 20%nat 9%nat) (L 204514 3%nat 36%nat) 21)) (Leaf (L 204571 20%nat 10%nat) (L 204515 3%nat 37%nat) 22)) (Leaf (L 204573 20%nat 11%nat) (L 204516 3%nat 38%nat) 23)) (Leaf (L 204575 20%nat 12%nat) (L 204517 3%nat 39%nat) 24)) (Leaf (L 204577 20%nat 13%nat) (L 204518 3%nat 40%nat) 25)) (Leaf (L 204579 20%nat 14%nat) (L 204519 3%nat 41%nat) 26)) (Leaf (L 204581 20%nat 15%nat) (L 204520 3%nat 42%nat) 27)) (Leaf (L 204583 20%nat 16%nat) (L 204521 3%nat 43%nat) 28)) (Leaf (L 204585 20%nat 17%nat) (L 204523 3%nat 44%nat) 29)) (Leaf (L 204587 20%nat 18%nat) (L 204524 3%nat 45%nat) 30)) (Leaf (L 204590 20%nat 19%nat) (L 204525 3%nat 46%nat) 31)) (Leaf (L 204592 20%nat 20%nat) (L 204526 3%nat 47%nat) 32)).
Lemma move_wired5:MoveTree.cert 5 move_tree5.
Proof.
 split;[reflexivity|]. split;[vm_compute;auto|]. split;[reflexivity|].
 apply (MoveTree.restore MoveTree.pages). vm_compute;repeat constructor;discriminate.
Qed.
