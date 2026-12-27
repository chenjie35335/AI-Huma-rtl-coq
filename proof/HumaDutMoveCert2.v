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
Definition move_tree2:=(Join (L 204277 268%nat 354%nat) (Join (L 204275 267%nat 979%nat) (Join (L 204272 267%nat 561%nat) (Join (L 204270 254%nat 99%nat) (Join (L 204268 250%nat 1011%nat) (Join (L 204266 250%nat 60%nat) (Join (L 204264 247%nat 85%nat) (Join (L 204262 222%nat 196%nat) (Join (L 204260 218%nat 213%nat) (Join (L 204258 198%nat 346%nat) (Join (L 204256 197%nat 272%nat) (Join (L 204254 196%nat 376%nat) (Join (L 204251 195%nat 7%nat) (Join (L 204249 193%nat 12%nat) (Join (L 204247 190%nat 522%nat) (Join (L 204245 168%nat 209%nat) (Join (L 204243 163%nat 188%nat) (Join (L 204241 162%nat 60%nat) (Join (L 204239 161%nat 109%nat) (Join (L 204237 160%nat 63%nat) (Join (L 204235 156%nat 990%nat) (Join (L 204233 134%nat 237%nat) (Join (L 204231 132%nat 805%nat) (Join (L 204229 130%nat 544%nat) (Join (L 204227 129%nat 113%nat) (Join (L 204225 123%nat 662%nat) (Join (L 204223 120%nat 373%nat) (Join (L 204221 117%nat 643%nat) (Join (L 204219 114%nat 28%nat) (Join (L 204217 107%nat 268%nat) (Join (L 204215 103%nat 28%nat) (Join (L 204213 67%nat 472%nat) (Leaf (L 204211 18%nat 72%nat) (L 204178 2%nat 725%nat) 0) (Leaf (L 204212 18%nat 73%nat) (L 204179 2%nat 726%nat) 1)) (Leaf (L 204214 18%nat 74%nat) (L 204180 2%nat 727%nat) 2)) (Leaf (L 204216 18%nat 75%nat) (L 204181 2%nat 728%nat) 3)) (Leaf (L 204218 18%nat 76%nat) (L 204182 2%nat 729%nat) 4)) (Leaf (L 204220 18%nat 77%nat) (L 204183 2%nat 730%nat) 5)) (Leaf (L 204222 18%nat 78%nat) (L 204184 2%nat 731%nat) 6)) (Leaf (L 204224 18%nat 79%nat) (L 204185 2%nat 732%nat) 7)) (Leaf (L 204226 18%nat 80%nat) (L 204186 2%nat 733%nat) 8)) (Leaf (L 204228 18%nat 81%nat) (L 204187 2%nat 734%nat) 9)) (Leaf (L 204230 18%nat 82%nat) (L 204188 2%nat 735%nat) 10)) (Leaf (L 204232 18%nat 83%nat) (L 204189 2%nat 736%nat) 11)) (Leaf (L 204234 18%nat 84%nat) (L 204190 2%nat 737%nat) 12)) (Leaf (L 204236 18%nat 85%nat) (L 204191 2%nat 738%nat) 13)) (Leaf (L 204238 18%nat 86%nat) (L 204192 2%nat 739%nat) 14)) (Leaf (L 204240 18%nat 87%nat) (L 204193 2%nat 740%nat) 15)) (Leaf (L 204242 18%nat 88%nat) (L 204194 2%nat 741%nat) 16)) (Leaf (L 204244 18%nat 89%nat) (L 204195 2%nat 742%nat) 17)) (Leaf (L 204246 18%nat 90%nat) (L 204196 2%nat 743%nat) 18)) (Leaf (L 204248 18%nat 91%nat) (L 204197 2%nat 744%nat) 19)) (Leaf (L 204250 18%nat 92%nat) (L 204198 2%nat 745%nat) 20)) (Leaf (L 204253 18%nat 93%nat) (L 204199 2%nat 746%nat) 21)) (Leaf (L 204255 18%nat 94%nat) (L 204200 2%nat 747%nat) 22)) (Leaf (L 204257 18%nat 95%nat) (L 204201 2%nat 748%nat) 23)) (Leaf (L 204259 18%nat 96%nat) (L 204202 2%nat 749%nat) 24)) (Leaf (L 204261 18%nat 97%nat) (L 204203 2%nat 750%nat) 25)) (Leaf (L 204263 18%nat 98%nat) (L 204204 2%nat 751%nat) 26)) (Leaf (L 204265 18%nat 99%nat) (L 204205 2%nat 752%nat) 27)) (Leaf (L 204267 18%nat 100%nat) (L 204206 2%nat 753%nat) 28)) (Leaf (L 204269 18%nat 101%nat) (L 204207 2%nat 754%nat) 29)) (Leaf (L 204271 18%nat 102%nat) (L 204208 2%nat 755%nat) 30)) (Leaf (L 204274 18%nat 103%nat) (L 204209 2%nat 756%nat) 31)) (Leaf (L 204276 18%nat 104%nat) (L 204210 2%nat 757%nat) 32)).
Lemma move_wired2:MoveTree.cert 2 move_tree2.
Proof.
 split;[reflexivity|]. split;[vm_compute;auto|]. split;[reflexivity|].
 apply (MoveTree.restore MoveTree.pages). vm_compute;repeat constructor;discriminate.
Qed.
