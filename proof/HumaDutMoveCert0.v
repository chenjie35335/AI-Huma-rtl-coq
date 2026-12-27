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
Definition move_tree0:=(Join (L 204078 268%nat 350%nat) (Join (L 204076 267%nat 975%nat) (Join (L 204074 267%nat 557%nat) (Join (L 204072 254%nat 95%nat) (Join (L 204070 250%nat 1007%nat) (Join (L 204068 250%nat 56%nat) (Join (L 204066 247%nat 81%nat) (Join (L 204064 222%nat 192%nat) (Join (L 204062 218%nat 209%nat) (Join (L 204060 198%nat 342%nat) (Join (L 204058 197%nat 268%nat) (Join (L 204056 196%nat 372%nat) (Join (L 204054 195%nat 3%nat) (Join (L 204052 193%nat 8%nat) (Join (L 204050 190%nat 518%nat) (Join (L 204048 168%nat 205%nat) (Join (L 204046 163%nat 184%nat) (Join (L 204044 162%nat 56%nat) (Join (L 204042 161%nat 56%nat) (Join (L 204040 160%nat 31%nat) (Join (L 204038 156%nat 948%nat) (Join (L 204036 134%nat 52%nat) (Join (L 204034 132%nat 742%nat) (Join (L 204032 130%nat 478%nat) (Join (L 204030 129%nat 44%nat) (Join (L 204028 123%nat 590%nat) (Join (L 204026 120%nat 265%nat) (Join (L 204024 117%nat 566%nat) (Join (L 204022 113%nat 111%nat) (Join (L 204020 107%nat 155%nat) (Join (L 204018 102%nat 751%nat) (Join (L 204016 67%nat 432%nat) (Leaf (L 204014 17%nat 274%nat) (L 203980 2%nat 295%nat) 0) (Leaf (L 204015 17%nat 275%nat) (L 203981 2%nat 296%nat) 1)) (Leaf (L 204017 17%nat 276%nat) (L 203982 2%nat 297%nat) 2)) (Leaf (L 204019 17%nat 277%nat) (L 203983 2%nat 298%nat) 3)) (Leaf (L 204021 17%nat 278%nat) (L 203984 2%nat 299%nat) 4)) (Leaf (L 204023 17%nat 279%nat) (L 203985 2%nat 300%nat) 5)) (Leaf (L 204025 17%nat 280%nat) (L 203986 2%nat 301%nat) 6)) (Leaf (L 204027 17%nat 281%nat) (L 203987 2%nat 302%nat) 7)) (Leaf (L 204029 17%nat 282%nat) (L 203988 2%nat 303%nat) 8)) (Leaf (L 204031 17%nat 283%nat) (L 203989 2%nat 304%nat) 9)) (Leaf (L 204033 17%nat 284%nat) (L 203990 2%nat 305%nat) 10)) (Leaf (L 204035 17%nat 285%nat) (L 203991 2%nat 306%nat) 11)) (Leaf (L 204037 17%nat 286%nat) (L 203992 2%nat 307%nat) 12)) (Leaf (L 204039 17%nat 287%nat) (L 203993 2%nat 308%nat) 13)) (Leaf (L 204041 17%nat 288%nat) (L 203994 2%nat 309%nat) 14)) (Leaf (L 204043 17%nat 289%nat) (L 203995 2%nat 310%nat) 15)) (Leaf (L 204045 17%nat 290%nat) (L 203996 2%nat 311%nat) 16)) (Leaf (L 204047 17%nat 291%nat) (L 203997 2%nat 312%nat) 17)) (Leaf (L 204049 17%nat 292%nat) (L 203998 2%nat 313%nat) 18)) (Leaf (L 204051 17%nat 293%nat) (L 203999 2%nat 314%nat) 19)) (Leaf (L 204053 17%nat 294%nat) (L 204000 2%nat 315%nat) 20)) (Leaf (L 204055 17%nat 295%nat) (L 204001 2%nat 316%nat) 21)) (Leaf (L 204057 17%nat 296%nat) (L 204003 2%nat 317%nat) 22)) (Leaf (L 204059 17%nat 297%nat) (L 204004 2%nat 318%nat) 23)) (Leaf (L 204061 17%nat 298%nat) (L 204005 2%nat 319%nat) 24)) (Leaf (L 204063 17%nat 299%nat) (L 204006 2%nat 320%nat) 25)) (Leaf (L 204065 17%nat 300%nat) (L 204007 2%nat 321%nat) 26)) (Leaf (L 204067 17%nat 301%nat) (L 204008 2%nat 322%nat) 27)) (Leaf (L 204069 17%nat 302%nat) (L 204009 2%nat 323%nat) 28)) (Leaf (L 204071 17%nat 303%nat) (L 204010 2%nat 324%nat) 29)) (Leaf (L 204073 17%nat 304%nat) (L 204011 2%nat 325%nat) 30)) (Leaf (L 204075 17%nat 305%nat) (L 204012 2%nat 326%nat) 31)) (Leaf (L 204077 17%nat 306%nat) (L 204013 2%nat 327%nat) 32)).
Lemma move_wired0:MoveTree.cert 0 move_tree0.
Proof.
 split;[reflexivity|]. split;[vm_compute;auto|]. split;[reflexivity|].
 apply (MoveTree.restore MoveTree.pages). vm_compute;repeat constructor;discriminate.
Qed.
