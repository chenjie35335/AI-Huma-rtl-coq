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
Definition spec_rows10:=[Path 30 256590 [(L 212051 2%nat 291%nat);(L 212053 2%nat 501%nat);(L 212055 2%nat 717%nat);(L 212058 2%nat 939%nat);(L 212060 2%nat 1167%nat);(L 212062 3%nat 1%nat);(L 212064 3%nat 241%nat);(L 212066 3%nat 487%nat)] [(L 212052 534%nat 367%nat);(L 212054 535%nat 33%nat);(L 212057 535%nat 67%nat);(L 212059 535%nat 101%nat);(L 212061 535%nat 135%nat);(L 212063 535%nat 169%nat);(L 212065 535%nat 203%nat);(L 212067 535%nat 237%nat)]
  (L 212069 538%nat 83%nat) (L 212070 539%nat 657%nat) (L 212071 541%nat 35%nat) (L 212072 538%nat 84%nat)
  [(L 212073 551%nat 176%nat);(L 212074 551%nat 177%nat);(L 212076 551%nat 178%nat);(L 212078 551%nat 179%nat);(L 212080 551%nat 180%nat);(L 212082 551%nat 181%nat);(L 212085 551%nat 182%nat);(L 212087 551%nat 183%nat)] [(L 212075 564%nat 1081%nat);(L 212077 568%nat 479%nat);(L 212079 570%nat 596%nat);(L 212081 573%nat 371%nat);(L 212084 575%nat 291%nat);(L 212086 577%nat 492%nat);(L 212088 579%nat 906%nat)] (L 212089 585%nat 132%nat);
Path 31 256591 [(L 212090 2%nat 292%nat);(L 212092 2%nat 502%nat);(L 212095 2%nat 718%nat);(L 212097 2%nat 940%nat);(L 212099 2%nat 1168%nat);(L 212101 3%nat 2%nat);(L 212103 3%nat 242%nat);(L 212105 3%nat 488%nat)] [(L 212091 535%nat 0%nat);(L 212093 535%nat 34%nat);(L 212096 535%nat 68%nat);(L 212098 535%nat 102%nat);(L 212100 535%nat 136%nat);(L 212102 535%nat 170%nat);(L 212104 535%nat 204%nat);(L 212106 535%nat 238%nat)]
  (L 212108 538%nat 85%nat) (L 212109 539%nat 658%nat) (L 212110 541%nat 36%nat) (L 212111 538%nat 86%nat)
  [(L 212112 551%nat 184%nat);(L 212113 551%nat 185%nat);(L 212115 551%nat 186%nat);(L 212117 551%nat 187%nat);(L 212119 551%nat 188%nat);(L 212122 551%nat 189%nat);(L 212124 551%nat 190%nat);(L 212126 551%nat 191%nat)] [(L 212114 564%nat 1082%nat);(L 212116 568%nat 480%nat);(L 212118 570%nat 597%nat);(L 212121 573%nat 372%nat);(L 212123 575%nat 292%nat);(L 212125 577%nat 493%nat);(L 212127 579%nat 907%nat)] (L 212129 585%nat 133%nat);
Path 32 256592 [(L 212130 2%nat 293%nat);(L 212133 2%nat 503%nat);(L 212135 2%nat 719%nat);(L 212137 2%nat 941%nat);(L 212139 2%nat 1169%nat);(L 212141 3%nat 3%nat);(L 212143 3%nat 243%nat);(L 212145 3%nat 489%nat)] [(L 212131 535%nat 1%nat);(L 212134 535%nat 35%nat);(L 212136 535%nat 69%nat);(L 212138 535%nat 103%nat);(L 212140 535%nat 137%nat);(L 212142 535%nat 171%nat);(L 212144 535%nat 205%nat);(L 212146 535%nat 239%nat)]
  (L 212148 538%nat 87%nat) (L 212149 539%nat 659%nat) (L 212150 541%nat 37%nat) (L 212151 538%nat 88%nat)
  [(L 212152 551%nat 192%nat);(L 212153 551%nat 193%nat);(L 212155 551%nat 194%nat);(L 212157 551%nat 195%nat);(L 212160 551%nat 196%nat);(L 212162 551%nat 197%nat);(L 212164 551%nat 198%nat);(L 212166 551%nat 199%nat)] [(L 212154 564%nat 1083%nat);(L 212156 568%nat 481%nat);(L 212159 570%nat 598%nat);(L 212161 573%nat 373%nat);(L 212163 575%nat 293%nat);(L 212165 577%nat 494%nat);(L 212167 579%nat 908%nat)] (L 212168 585%nat 134%nat)].
Lemma spec_cert10:Forall (fun p=>SpecMap.trace (fst p) (snd p)) (combine (seq 30 3) spec_rows10).
Proof. apply (SpecCache.rows [2;3;534;535;538;539;541;551;564;568;570;573;575;577;579;585]%nat). do 3 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]). constructor. Qed.
