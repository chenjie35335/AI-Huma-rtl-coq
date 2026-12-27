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
Definition move_tree4:=(Join (L 204489 268%nat 358%nat) (Join (L 204487 267%nat 983%nat) (Join (L 204485 267%nat 565%nat) (Join (L 204483 254%nat 103%nat) (Join (L 204481 250%nat 1015%nat) (Join (L 204479 250%nat 64%nat) (Join (L 204477 247%nat 89%nat) (Join (L 204475 222%nat 200%nat) (Join (L 204473 218%nat 217%nat) (Join (L 204470 198%nat 350%nat) (Join (L 204468 197%nat 276%nat) (Join (L 204466 196%nat 380%nat) (Join (L 204464 195%nat 11%nat) (Join (L 204462 193%nat 16%nat) (Join (L 204460 190%nat 526%nat) (Join (L 204458 168%nat 213%nat) (Join (L 204456 163%nat 192%nat) (Join (L 204454 162%nat 64%nat) (Join (L 204452 161%nat 113%nat) (Join (L 204448 160%nat 67%nat) (Join (L 204446 156%nat 994%nat) (Join (L 204444 134%nat 241%nat) (Join (L 204442 132%nat 816%nat) (Join (L 204440 130%nat 558%nat) (Join (L 204438 129%nat 127%nat) (Join (L 204436 123%nat 676%nat) (Join (L 204434 120%nat 408%nat) (Join (L 204432 117%nat 663%nat) (Join (L 204430 114%nat 46%nat) (Join (L 204427 107%nat 327%nat) (Join (L 204425 103%nat 91%nat) (Join (L 204423 67%nat 512%nat) (Leaf (L 204421 19%nat 81%nat) (L 204385 2%nat 1179%nat) 0) (Leaf (L 204422 19%nat 82%nat) (L 204386 2%nat 1180%nat) 1)) (Leaf (L 204424 19%nat 83%nat) (L 204387 2%nat 1181%nat) 2)) (Leaf (L 204426 19%nat 84%nat) (L 204388 2%nat 1182%nat) 3)) (Leaf (L 204429 19%nat 85%nat) (L 204389 2%nat 1183%nat) 4)) (Leaf (L 204431 19%nat 86%nat) (L 204390 2%nat 1184%nat) 5)) (Leaf (L 204433 19%nat 87%nat) (L 204391 2%nat 1185%nat) 6)) (Leaf (L 204435 19%nat 88%nat) (L 204392 2%nat 1186%nat) 7)) (Leaf (L 204437 19%nat 89%nat) (L 204394 2%nat 1187%nat) 8)) (Leaf (L 204439 19%nat 90%nat) (L 204395 2%nat 1188%nat) 9)) (Leaf (L 204441 19%nat 91%nat) (L 204396 2%nat 1189%nat) 10)) (Leaf (L 204443 19%nat 92%nat) (L 204397 2%nat 1190%nat) 11)) (Leaf (L 204445 19%nat 93%nat) (L 204398 2%nat 1191%nat) 12)) (Leaf (L 204447 19%nat 94%nat) (L 204399 2%nat 1192%nat) 13)) (Leaf (L 204451 19%nat 95%nat) (L 204400 2%nat 1193%nat) 14)) (Leaf (L 204453 19%nat 96%nat) (L 204401 2%nat 1194%nat) 15)) (Leaf (L 204455 19%nat 97%nat) (L 204402 2%nat 1195%nat) 16)) (Leaf (L 204457 19%nat 98%nat) (L 204403 2%nat 1196%nat) 17)) (Leaf (L 204459 19%nat 99%nat) (L 204405 2%nat 1197%nat) 18)) (Leaf (L 204461 19%nat 100%nat) (L 204406 2%nat 1198%nat) 19)) (Leaf (L 204463 19%nat 101%nat) (L 204407 2%nat 1199%nat) 20)) (Leaf (L 204465 19%nat 102%nat) (L 204408 2%nat 1200%nat) 21)) (Leaf (L 204467 19%nat 103%nat) (L 204409 2%nat 1201%nat) 22)) (Leaf (L 204469 19%nat 104%nat) (L 204410 2%nat 1202%nat) 23)) (Leaf (L 204472 19%nat 105%nat) (L 204411 2%nat 1203%nat) 24)) (Leaf (L 204474 19%nat 106%nat) (L 204412 2%nat 1204%nat) 25)) (Leaf (L 204476 19%nat 107%nat) (L 204413 2%nat 1205%nat) 26)) (Leaf (L 204478 19%nat 108%nat) (L 204414 2%nat 1206%nat) 27)) (Leaf (L 204480 19%nat 109%nat) (L 204416 2%nat 1207%nat) 28)) (Leaf (L 204482 19%nat 110%nat) (L 204417 2%nat 1208%nat) 29)) (Leaf (L 204484 19%nat 111%nat) (L 204418 2%nat 1209%nat) 30)) (Leaf (L 204486 19%nat 112%nat) (L 204419 2%nat 1210%nat) 31)) (Leaf (L 204488 19%nat 113%nat) (L 204420 2%nat 1211%nat) 32)).
Lemma move_wired4:MoveTree.cert 4 move_tree4.
Proof.
 split;[reflexivity|]. split;[vm_compute;auto|]. split;[reflexivity|].
 apply (MoveTree.restore MoveTree.pages). vm_compute;repeat constructor;discriminate.
Qed.
