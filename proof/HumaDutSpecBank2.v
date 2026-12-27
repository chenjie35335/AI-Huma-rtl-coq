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
Definition spec_rows2:=[Path 6 256596 [(L 211111 2%nat 267%nat);(L 211113 2%nat 477%nat);(L 211117 2%nat 693%nat);(L 211119 2%nat 915%nat);(L 211121 2%nat 1143%nat);(L 211123 2%nat 1377%nat);(L 211125 3%nat 217%nat);(L 211127 3%nat 463%nat)] [(L 211112 534%nat 343%nat);(L 211114 535%nat 9%nat);(L 211118 535%nat 43%nat);(L 211120 535%nat 77%nat);(L 211122 535%nat 111%nat);(L 211124 535%nat 145%nat);(L 211126 535%nat 179%nat);(L 211128 535%nat 213%nat)]
  (L 211130 538%nat 35%nat) (L 211131 539%nat 633%nat) (L 211132 541%nat 11%nat) (L 211133 538%nat 36%nat)
  [(L 211134 550%nat 254%nat);(L 211135 550%nat 255%nat);(L 211137 550%nat 256%nat);(L 211139 550%nat 257%nat);(L 211141 550%nat 258%nat);(L 211144 550%nat 259%nat);(L 211146 550%nat 260%nat);(L 211148 550%nat 261%nat)] [(L 211136 564%nat 1057%nat);(L 211138 568%nat 455%nat);(L 211140 570%nat 572%nat);(L 211143 573%nat 347%nat);(L 211145 575%nat 267%nat);(L 211147 577%nat 468%nat);(L 211149 579%nat 882%nat)] (L 211150 585%nat 108%nat);
Path 7 256597 [(L 211151 2%nat 268%nat);(L 211154 2%nat 478%nat);(L 211156 2%nat 694%nat);(L 211158 2%nat 916%nat);(L 211160 2%nat 1144%nat);(L 211162 2%nat 1378%nat);(L 211164 3%nat 218%nat);(L 211166 3%nat 464%nat)] [(L 211152 534%nat 344%nat);(L 211155 535%nat 10%nat);(L 211157 535%nat 44%nat);(L 211159 535%nat 78%nat);(L 211161 535%nat 112%nat);(L 211163 535%nat 146%nat);(L 211165 535%nat 180%nat);(L 211167 535%nat 214%nat)]
  (L 211169 538%nat 37%nat) (L 211170 539%nat 634%nat) (L 211171 541%nat 12%nat) (L 211172 538%nat 38%nat)
  [(L 211173 550%nat 262%nat);(L 211174 550%nat 263%nat);(L 211176 550%nat 264%nat);(L 211178 550%nat 265%nat);(L 211181 550%nat 266%nat);(L 211183 550%nat 267%nat);(L 211185 550%nat 268%nat);(L 211187 550%nat 269%nat)] [(L 211175 564%nat 1058%nat);(L 211177 568%nat 456%nat);(L 211180 570%nat 573%nat);(L 211182 573%nat 348%nat);(L 211184 575%nat 268%nat);(L 211186 577%nat 469%nat);(L 211188 579%nat 883%nat)] (L 211189 585%nat 109%nat);
Path 8 256598 [(L 211190 2%nat 269%nat);(L 211193 2%nat 479%nat);(L 211195 2%nat 695%nat);(L 211197 2%nat 917%nat);(L 211199 2%nat 1145%nat);(L 211201 2%nat 1379%nat);(L 211203 3%nat 219%nat);(L 211206 3%nat 465%nat)] [(L 211192 534%nat 345%nat);(L 211194 535%nat 11%nat);(L 211196 535%nat 45%nat);(L 211198 535%nat 79%nat);(L 211200 535%nat 113%nat);(L 211202 535%nat 147%nat);(L 211204 535%nat 181%nat);(L 211207 535%nat 215%nat)]
  (L 211208 538%nat 39%nat) (L 211209 539%nat 635%nat) (L 211210 541%nat 13%nat) (L 211211 538%nat 40%nat)
  [(L 211212 551%nat 0%nat);(L 211213 551%nat 1%nat);(L 211215 551%nat 2%nat);(L 211218 551%nat 3%nat);(L 211220 551%nat 4%nat);(L 211222 551%nat 5%nat);(L 211224 551%nat 6%nat);(L 211226 551%nat 7%nat)] [(L 211214 564%nat 1059%nat);(L 211217 568%nat 457%nat);(L 211219 570%nat 574%nat);(L 211221 573%nat 349%nat);(L 211223 575%nat 269%nat);(L 211225 577%nat 470%nat);(L 211227 579%nat 884%nat)] (L 211228 585%nat 110%nat)].
Lemma spec_cert2:Forall (fun p=>SpecMap.trace (fst p) (snd p)) (combine (seq 6 3) spec_rows2).
Proof. apply (SpecCache.rows [2;3;534;535;538;539;541;550;564;568;570;573;575;577;579;585;551]%nat). do 3 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]). constructor. Qed.
