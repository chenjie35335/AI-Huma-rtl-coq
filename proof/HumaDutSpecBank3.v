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
Definition spec_rows3:=[Path 9 256599 [(L 211229 2%nat 270%nat);(L 211231 2%nat 480%nat);(L 211233 2%nat 696%nat);(L 211235 2%nat 918%nat);(L 211237 2%nat 1146%nat);(L 211239 2%nat 1380%nat);(L 211241 3%nat 220%nat);(L 211244 3%nat 466%nat)] [(L 211230 534%nat 346%nat);(L 211232 535%nat 12%nat);(L 211234 535%nat 46%nat);(L 211236 535%nat 80%nat);(L 211238 535%nat 114%nat);(L 211240 535%nat 148%nat);(L 211243 535%nat 182%nat);(L 211245 535%nat 216%nat)]
  (L 211246 538%nat 41%nat) (L 211247 539%nat 636%nat) (L 211248 541%nat 14%nat) (L 211249 538%nat 42%nat)
  [(L 211250 551%nat 8%nat);(L 211251 551%nat 9%nat);(L 211254 551%nat 10%nat);(L 211256 551%nat 11%nat);(L 211258 551%nat 12%nat);(L 211260 551%nat 13%nat);(L 211262 551%nat 14%nat);(L 211264 551%nat 15%nat)] [(L 211253 564%nat 1060%nat);(L 211255 568%nat 458%nat);(L 211257 570%nat 575%nat);(L 211259 573%nat 350%nat);(L 211261 575%nat 270%nat);(L 211263 577%nat 471%nat);(L 211265 579%nat 885%nat)] (L 211267 585%nat 111%nat);
Path 10 256568 [(L 211268 2%nat 271%nat);(L 211270 2%nat 481%nat);(L 211272 2%nat 697%nat);(L 211274 2%nat 919%nat);(L 211276 2%nat 1147%nat);(L 211278 2%nat 1381%nat);(L 211281 3%nat 221%nat);(L 211283 3%nat 467%nat)] [(L 211269 534%nat 347%nat);(L 211271 535%nat 13%nat);(L 211273 535%nat 47%nat);(L 211275 535%nat 81%nat);(L 211277 535%nat 115%nat);(L 211279 535%nat 149%nat);(L 211282 535%nat 183%nat);(L 211284 535%nat 217%nat)]
  (L 211285 538%nat 43%nat) (L 211286 539%nat 637%nat) (L 211287 541%nat 15%nat) (L 211288 538%nat 44%nat)
  [(L 211289 551%nat 16%nat);(L 211291 551%nat 17%nat);(L 211293 551%nat 18%nat);(L 211295 551%nat 19%nat);(L 211297 551%nat 20%nat);(L 211299 551%nat 21%nat);(L 211301 551%nat 22%nat);(L 211303 551%nat 23%nat)] [(L 211292 564%nat 1061%nat);(L 211294 568%nat 459%nat);(L 211296 570%nat 576%nat);(L 211298 573%nat 351%nat);(L 211300 575%nat 271%nat);(L 211302 577%nat 472%nat);(L 211304 579%nat 886%nat)] (L 211306 585%nat 112%nat);
Path 11 256569 [(L 211307 2%nat 272%nat);(L 211309 2%nat 482%nat);(L 211311 2%nat 698%nat);(L 211313 2%nat 920%nat);(L 211315 2%nat 1148%nat);(L 211318 2%nat 1382%nat);(L 211320 3%nat 222%nat);(L 211322 3%nat 468%nat)] [(L 211308 534%nat 348%nat);(L 211310 535%nat 14%nat);(L 211312 535%nat 48%nat);(L 211314 535%nat 82%nat);(L 211316 535%nat 116%nat);(L 211319 535%nat 150%nat);(L 211321 535%nat 184%nat);(L 211323 535%nat 218%nat)]
  (L 211324 538%nat 45%nat) (L 211325 539%nat 638%nat) (L 211326 541%nat 16%nat) (L 211327 538%nat 46%nat)
  [(L 211329 551%nat 24%nat);(L 211330 551%nat 25%nat);(L 211332 551%nat 26%nat);(L 211334 551%nat 27%nat);(L 211336 551%nat 28%nat);(L 211338 551%nat 29%nat);(L 211340 551%nat 30%nat);(L 211342 551%nat 31%nat)] [(L 211331 564%nat 1062%nat);(L 211333 568%nat 460%nat);(L 211335 570%nat 577%nat);(L 211337 573%nat 352%nat);(L 211339 575%nat 272%nat);(L 211341 577%nat 473%nat);(L 211343 579%nat 887%nat)] (L 211345 585%nat 113%nat)].
Lemma spec_cert3:Forall (fun p=>SpecMap.trace (fst p) (snd p)) (combine (seq 9 3) spec_rows3).
Proof. apply (SpecCache.rows [2;3;534;535;538;539;541;551;564;568;570;573;575;577;579;585]%nat). do 3 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]). constructor. Qed.
