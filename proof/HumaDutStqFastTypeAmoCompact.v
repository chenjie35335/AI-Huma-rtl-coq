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
From Huma Require Import HumaDutWbRobMask HumaDutGprOrigin HumaDutGprOriginCert
 HumaDutGprOriginMatch HumaDutMatchDecode HumaDutTrapLogic HumaDutReadRoute.
From Huma Require Import HumaDutGprOriginCommit HumaDutSqNextReplay HumaDutSqNextDispatch
 HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutMatchPipeEdge HumaDutMatchRoutes HumaDutMatchPath
 HumaDutMatchMux HumaDutMatchReplay HumaDutWbRobRest HumaDutWbRobCapture HumaDutStq
 HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutSqNextControl HumaDutSqNextPermit HumaDutMemReadyPermit
 HumaDutStqFastTypeOpen HumaDutStqFastTypeScPath HumaDutReclaim HumaDutCsrIrq HumaDutSqNextPins
 HumaDutLoadAddress HumaDutArbBus HumaDutStqTrace HumaDutReadRoute.
From Huma Require Import HumaDutGprPermitPins HumaDutExLoadBits.
Import WbRobMask GprPermitFast.
From Huma Require Import HumaDutStqFastTypeAmoTree HumaDutStqFastTypeAmoBus.
Import StqFastTypeAmoTree.
Module B165 := StqFastTypeAmoBus.
From Huma Require Import HumaDutStqFastTypeAmoSlots.
Import StqFastTypeAmoSlots.
Module StqFastTypeAmoCompact.
Definition ports i:=nth i [
 (Merge (ReadZero.L 224347 650 969) (Merge (ReadZero.L 224345 649 734) (Merge (ReadZero.L 224343 649 96) (Merge (ReadZero.L 224341 644 332) (Merge (ReadZero.L 224339 643 550) (Merge (ReadZero.L 224337 642 640) (Merge (ReadZero.L 224335 641 451) (Mask (ReadZero.L 224333 626 0) 0 (Tap 224315 1 None 444 37))
 (Mask (ReadZero.L 224334 627 13) 1 (Tap 224317 1 None 456 896)))
 (Mask (ReadZero.L 224336 629 12) 2 (Tap 224319 1 None 459 77)))
 (Mask (ReadZero.L 224338 631 11) 3 (Tap 224321 1 None 459 137)))
 (Mask (ReadZero.L 224340 633 10) 4 (Tap 224323 1 None 459 197)))
 (Mask (ReadZero.L 224342 635 9) 5 (Tap 224325 1 None 459 257)))
 (Mask (ReadZero.L 224344 637 8) 6 (Tap 224327 1 None 460 30)))
 (Mask (ReadZero.L 224346 639 7) 7 (Tap 224329 1 None 460 90)));
 (Merge (ReadZero.L 224381 650 970) (Merge (ReadZero.L 224379 649 735) (Merge (ReadZero.L 224377 649 97) (Merge (ReadZero.L 224375 644 333) (Merge (ReadZero.L 224373 643 551) (Merge (ReadZero.L 224371 642 641) (Merge (ReadZero.L 224369 641 452) (Mask (ReadZero.L 224367 626 1) 0 (Tap 224349 1 None 444 38))
 (Mask (ReadZero.L 224368 628 0) 1 (Tap 224352 1 None 456 897)))
 (Mask (ReadZero.L 224370 629 13) 2 (Tap 224354 1 None 459 78)))
 (Mask (ReadZero.L 224372 631 12) 3 (Tap 224356 1 None 459 138)))
 (Mask (ReadZero.L 224374 633 11) 4 (Tap 224359 1 None 459 198)))
 (Mask (ReadZero.L 224376 635 10) 5 (Tap 224361 1 None 459 258)))
 (Mask (ReadZero.L 224378 637 9) 6 (Tap 224363 1 None 460 31)))
 (Mask (ReadZero.L 224380 639 8) 7 (Tap 224365 1 None 460 91)));
 (Merge (ReadZero.L 224415 650 971) (Merge (ReadZero.L 224413 649 736) (Merge (ReadZero.L 224411 649 98) (Merge (ReadZero.L 224409 644 334) (Merge (ReadZero.L 224407 643 552) (Merge (ReadZero.L 224404 642 642) (Merge (ReadZero.L 224402 641 453) (Mask (ReadZero.L 224400 626 2) 0 (Tap 224383 1 None 444 39))
 (Mask (ReadZero.L 224401 628 1) 1 (Tap 224385 1 None 456 898)))
 (Mask (ReadZero.L 224403 630 0) 2 (Tap 224387 1 None 459 79)))
 (Mask (ReadZero.L 224405 631 13) 3 (Tap 224389 1 None 459 139)))
 (Mask (ReadZero.L 224408 633 12) 4 (Tap 224392 1 None 459 199)))
 (Mask (ReadZero.L 224410 635 11) 5 (Tap 224394 1 None 459 259)))
 (Mask (ReadZero.L 224412 637 10) 6 (Tap 224396 1 None 460 32)))
 (Mask (ReadZero.L 224414 639 9) 7 (Tap 224398 1 None 460 92)));
 (Merge (ReadZero.L 224449 650 972) (Merge (ReadZero.L 224447 649 737) (Merge (ReadZero.L 224445 649 99) (Merge (ReadZero.L 224443 644 335) (Merge (ReadZero.L 224441 643 553) (Merge (ReadZero.L 224439 642 643) (Merge (ReadZero.L 224437 641 454) (Mask (ReadZero.L 224435 626 3) 0 (Tap 224417 1 None 444 40))
 (Mask (ReadZero.L 224436 628 2) 1 (Tap 224420 1 None 456 899)))
 (Mask (ReadZero.L 224438 630 1) 2 (Tap 224422 1 None 459 80)))
 (Mask (ReadZero.L 224440 632 0) 3 (Tap 224424 1 None 459 140)))
 (Mask (ReadZero.L 224442 633 13) 4 (Tap 224426 1 None 459 200)))
 (Mask (ReadZero.L 224444 635 12) 5 (Tap 224428 1 None 459 260)))
 (Mask (ReadZero.L 224446 637 11) 6 (Tap 224430 1 None 460 33)))
 (Mask (ReadZero.L 224448 639 10) 7 (Tap 224432 1 None 460 93)))] (Mask (ReadZero.L 0 0 0) 0 (Tap 0 1 None 0 0)).
Definition pages:=[444;456;459;460;626;627;628;629;630;631;632;633;635;637;639;641;642;643;644;649;650]%nat.
Lemma checked : let f:=cache pages in forallb (fun i=>verify f 168 compact 8 (ports i)) (seq 0 4)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma pins i : (i<4)%nat -> verify (cache pages) 168 compact 8 (ports i)=true.
Proof. intro I. exact (proj1 (forallb_forall _ _) checked i (proj2 (in_seq 4 0 i) ltac:(lia))). Qed.
Lemma turn d st i : observed d st -> (i<4)%nat -> hit st (ports i) 130 ->
 exists k, (k<8)%nat /\ route st (ports i) k /\ data st (compact k) 130.
Proof.
 intros H I. exact (proj2 (recover _ _ H pages 168 compact 8 130 (ports i)
  ltac:(auto) ltac:(lia) (fun j J=>proj1 (lane j J)) (pins i I))).
Qed.
End StqFastTypeAmoCompact.
