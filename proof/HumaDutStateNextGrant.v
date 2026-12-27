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
Module StateNextGrant.
Import ExMulMask.
Definition raw := Cat (Cat (Cat (pin 169210 390 26 1) (pin 169049 390 25 1))
  (Cat (pin 168889 390 24 1) (pin 168732 390 23 1)))
  (Cat (Cat (pin 168514 390 22 1) (pin 168372 390 21 1))
       (Cat (pin 168267 390 20 1) (pin 168027 390 19 1))).
Record row := Row { granted:link; candidate:link; invert:link; left:link; available:link }.
Definition none := L 0 0 0.
Definition rows := [
 Row (L 174995 402 40) (L 174984 395 21) (L 175033 405 10) (L 175038 407 348) (L 175054 395 22);
 Row (L 175080 418 9) (L 175076 416 411) (L 175105 419 399) (L 175109 425 111) (L 175121 416 412);
 Row (L 175143 436 327) (L 175138 433 5) (L 175167 439 462) (L 175172 441 1063) (L 175185 433 6);
 Row (L 175204 451 587) (L 175201 448 216) (L 175229 452 625) (L 175234 454 343) (L 175246 448 217);
 Row (L 175269 461 199) (L 175263 457 950) (L 175290 465 10) (L 175297 466 665) (L 175309 457 951);
 Row (L 175330 474 878) (L 175326 472 878) (L 175355 477 109) (L 175359 481 700) (L 175371 472 879);
 Row (L 175392 485 190) (L 175388 483 888) (L 175415 487 90) (L 175420 492 370) (L 175434 483 889);
 Row (L 175455 502 223) (L 175451 501 531) none none (L 175483 501 532)].
Definition line k := nth k rows (Row none none none none none).
Definition pool k := match k with O => raw | S x => let l:=left (line x) in pin (id l) (ReadZero.page l) (idx l) 8 end.
Definition wired k :=
 let r:=line k in let bits:=pool k in
 width bits=8 /\ valid bits /\ atwidth (candidate r) 8 /\ atwidth (available r) 1 /\
 drives (granted r) 8 (VExprBinOp VBinBAnd (expr bits) (op (candidate r))).
Definition clears k :=
 let r:=line k in let bits:=pool k in
 drives (invert r) 8 (VExprUniOp VUniNeg (RV.resize 8 (op (granted r)))) /\
 drives (left r) 8 (VExprBinOp VBinBAnd (expr bits) (op (invert r))).
Lemma wires k : (k<8)%nat -> wired k.
Proof. intro K. do 8 (destruct k;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Lemma clearers k : (k<7)%nat -> clears k.
Proof. intro K. do 7 (destruct k;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Definition stock st k := data st (pool k).
Definition took st k i := Z.testbit (word st (id (granted (line k)))) (Z.of_nat i).
End StateNextGrant.
