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
Definition move_tree3:=(Join (L 204384 268%nat 356%nat) (Join (L 204380 267%nat 981%nat) (Join (L 204378 267%nat 563%nat) (Join (L 204376 254%nat 101%nat) (Join (L 204374 250%nat 1013%nat) (Join (L 204372 250%nat 62%nat) (Join (L 204370 247%nat 87%nat) (Join (L 204368 222%nat 198%nat) (Join (L 204366 218%nat 215%nat) (Join (L 204364 198%nat 348%nat) (Join (L 204362 197%nat 274%nat) (Join (L 204359 196%nat 378%nat) (Join (L 204357 195%nat 9%nat) (Join (L 204355 193%nat 14%nat) (Join (L 204353 190%nat 524%nat) (Join (L 204351 168%nat 211%nat) (Join (L 204349 163%nat 190%nat) (Join (L 204347 162%nat 62%nat) (Join (L 204345 161%nat 111%nat) (Join (L 204343 160%nat 65%nat) (Join (L 204341 156%nat 992%nat) (Join (L 204338 134%nat 239%nat) (Join (L 204336 132%nat 812%nat) (Join (L 204334 130%nat 551%nat) (Join (L 204332 129%nat 120%nat) (Join (L 204330 123%nat 669%nat) (Join (L 204328 120%nat 392%nat) (Join (L 204326 117%nat 653%nat) (Join (L 204324 114%nat 37%nat) (Join (L 204322 107%nat 299%nat) (Join (L 204320 103%nat 61%nat) (Join (L 204317 67%nat 492%nat) (Leaf (L 204315 18%nat 180%nat) (L 204278 2%nat 949%nat) 0) (Leaf (L 204316 18%nat 181%nat) (L 204279 2%nat 950%nat) 1)) (Leaf (L 204318 18%nat 182%nat) (L 204280 2%nat 951%nat) 2)) (Leaf (L 204321 18%nat 183%nat) (L 204281 2%nat 952%nat) 3)) (Leaf (L 204323 18%nat 184%nat) (L 204282 2%nat 953%nat) 4)) (Leaf (L 204325 18%nat 185%nat) (L 204283 2%nat 954%nat) 5)) (Leaf (L 204327 18%nat 186%nat) (L 204285 2%nat 955%nat) 6)) (Leaf (L 204329 18%nat 187%nat) (L 204286 2%nat 956%nat) 7)) (Leaf (L 204331 18%nat 188%nat) (L 204287 2%nat 957%nat) 8)) (Leaf (L 204333 18%nat 189%nat) (L 204288 2%nat 958%nat) 9)) (Leaf (L 204335 18%nat 190%nat) (L 204289 2%nat 959%nat) 10)) (Leaf (L 204337 18%nat 191%nat) (L 204290 2%nat 960%nat) 11)) (Leaf (L 204339 18%nat 192%nat) (L 204291 2%nat 961%nat) 12)) (Leaf (L 204342 18%nat 193%nat) (L 204292 2%nat 962%nat) 13)) (Leaf (L 204344 18%nat 194%nat) (L 204293 2%nat 963%nat) 14)) (Leaf (L 204346 18%nat 195%nat) (L 204294 2%nat 964%nat) 15)) (Leaf (L 204348 18%nat 196%nat) (L 204297 2%nat 965%nat) 16)) (Leaf (L 204350 18%nat 197%nat) (L 204298 2%nat 966%nat) 17)) (Leaf (L 204352 18%nat 198%nat) (L 204299 2%nat 967%nat) 18)) (Leaf (L 204354 18%nat 199%nat) (L 204300 2%nat 968%nat) 19)) (Leaf (L 204356 18%nat 200%nat) (L 204301 2%nat 969%nat) 20)) (Leaf (L 204358 18%nat 201%nat) (L 204302 2%nat 970%nat) 21)) (Leaf (L 204360 18%nat 202%nat) (L 204303 2%nat 971%nat) 22)) (Leaf (L 204363 18%nat 203%nat) (L 204304 2%nat 972%nat) 23)) (Leaf (L 204365 18%nat 204%nat) (L 204305 2%nat 973%nat) 24)) (Leaf (L 204367 18%nat 205%nat) (L 204306 2%nat 974%nat) 25)) (Leaf (L 204369 18%nat 206%nat) (L 204308 2%nat 975%nat) 26)) (Leaf (L 204371 19%nat 0%nat) (L 204309 2%nat 976%nat) 27)) (Leaf (L 204373 19%nat 1%nat) (L 204310 2%nat 977%nat) 28)) (Leaf (L 204375 19%nat 2%nat) (L 204311 2%nat 978%nat) 29)) (Leaf (L 204377 19%nat 3%nat) (L 204312 2%nat 979%nat) 30)) (Leaf (L 204379 19%nat 4%nat) (L 204313 2%nat 980%nat) 31)) (Leaf (L 204381 19%nat 5%nat) (L 204314 2%nat 981%nat) 32)).
Lemma move_wired3:MoveTree.cert 3 move_tree3.
Proof.
 split;[reflexivity|]. split;[vm_compute;auto|]. split;[reflexivity|].
 apply (MoveTree.restore MoveTree.pages). vm_compute;repeat constructor;discriminate.
Qed.
