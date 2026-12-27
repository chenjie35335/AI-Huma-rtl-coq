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
Definition move_tree1:=(Join (L 204177 268%nat 352%nat) (Join (L 204175 267%nat 977%nat) (Join (L 204173 267%nat 559%nat) (Join (L 204171 254%nat 97%nat) (Join (L 204169 250%nat 1009%nat) (Join (L 204167 250%nat 58%nat) (Join (L 204165 247%nat 83%nat) (Join (L 204163 222%nat 194%nat) (Join (L 204161 218%nat 211%nat) (Join (L 204159 198%nat 344%nat) (Join (L 204157 197%nat 270%nat) (Join (L 204155 196%nat 374%nat) (Join (L 204153 195%nat 5%nat) (Join (L 204151 193%nat 10%nat) (Join (L 204149 190%nat 520%nat) (Join (L 204147 168%nat 207%nat) (Join (L 204145 163%nat 186%nat) (Join (L 204143 162%nat 58%nat) (Join (L 204141 161%nat 107%nat) (Join (L 204139 160%nat 61%nat) (Join (L 204137 156%nat 988%nat) (Join (L 204135 134%nat 232%nat) (Join (L 204133 132%nat 798%nat) (Join (L 204131 130%nat 534%nat) (Join (L 204129 129%nat 100%nat) (Join (L 204127 123%nat 646%nat) (Join (L 204125 120%nat 339%nat) (Join (L 204123 117%nat 618%nat) (Join (L 204121 114%nat 1%nat) (Join (L 204119 107%nat 234%nat) (Join (L 204117 102%nat 790%nat) (Join (L 204115 67%nat 452%nat) (Leaf (L 204113 17%nat 382%nat) (L 204079 2%nat 507%nat) 0) (Leaf (L 204114 17%nat 383%nat) (L 204080 2%nat 508%nat) 1)) (Leaf (L 204116 17%nat 384%nat) (L 204081 2%nat 509%nat) 2)) (Leaf (L 204118 17%nat 385%nat) (L 204083 2%nat 510%nat) 3)) (Leaf (L 204120 17%nat 386%nat) (L 204084 2%nat 511%nat) 4)) (Leaf (L 204122 17%nat 387%nat) (L 204085 2%nat 512%nat) 5)) (Leaf (L 204124 17%nat 388%nat) (L 204086 2%nat 513%nat) 6)) (Leaf (L 204126 17%nat 389%nat) (L 204087 2%nat 514%nat) 7)) (Leaf (L 204128 17%nat 390%nat) (L 204088 2%nat 515%nat) 8)) (Leaf (L 204130 17%nat 391%nat) (L 204089 2%nat 516%nat) 9)) (Leaf (L 204132 17%nat 392%nat) (L 204090 2%nat 517%nat) 10)) (Leaf (L 204134 17%nat 393%nat) (L 204091 2%nat 518%nat) 11)) (Leaf (L 204136 17%nat 394%nat) (L 204092 2%nat 519%nat) 12)) (Leaf (L 204138 17%nat 395%nat) (L 204093 2%nat 520%nat) 13)) (Leaf (L 204140 17%nat 396%nat) (L 204094 2%nat 521%nat) 14)) (Leaf (L 204142 17%nat 397%nat) (L 204095 2%nat 522%nat) 15)) (Leaf (L 204144 17%nat 398%nat) (L 204096 2%nat 523%nat) 16)) (Leaf (L 204146 17%nat 399%nat) (L 204097 2%nat 524%nat) 17)) (Leaf (L 204148 17%nat 400%nat) (L 204098 2%nat 525%nat) 18)) (Leaf (L 204150 17%nat 401%nat) (L 204099 2%nat 526%nat) 19)) (Leaf (L 204152 17%nat 402%nat) (L 204100 2%nat 527%nat) 20)) (Leaf (L 204154 17%nat 403%nat) (L 204101 2%nat 528%nat) 21)) (Leaf (L 204156 17%nat 404%nat) (L 204102 2%nat 529%nat) 22)) (Leaf (L 204158 17%nat 405%nat) (L 204103 2%nat 530%nat) 23)) (Leaf (L 204160 17%nat 406%nat) (L 204104 2%nat 531%nat) 24)) (Leaf (L 204162 17%nat 407%nat) (L 204105 2%nat 532%nat) 25)) (Leaf (L 204164 17%nat 408%nat) (L 204106 2%nat 533%nat) 26)) (Leaf (L 204166 17%nat 409%nat) (L 204107 2%nat 534%nat) 27)) (Leaf (L 204168 17%nat 410%nat) (L 204108 2%nat 535%nat) 28)) (Leaf (L 204170 17%nat 411%nat) (L 204109 2%nat 536%nat) 29)) (Leaf (L 204172 17%nat 412%nat) (L 204110 2%nat 537%nat) 30)) (Leaf (L 204174 17%nat 413%nat) (L 204111 2%nat 538%nat) 31)) (Leaf (L 204176 17%nat 414%nat) (L 204112 2%nat 539%nat) 32)).
Lemma move_wired1:MoveTree.cert 1 move_tree1.
Proof.
 split;[reflexivity|]. split;[vm_compute;auto|]. split;[reflexivity|].
 apply (MoveTree.restore MoveTree.pages). vm_compute;repeat constructor;discriminate.
Qed.
