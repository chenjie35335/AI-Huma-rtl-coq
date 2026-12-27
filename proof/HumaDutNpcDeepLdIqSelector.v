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
From Huma Require Import HumaDutEdge HumaDutLoadCore HumaDutReadZero HumaDutMatchDecodeBus
 HumaDutRobDoneHead HumaDutRobDoneCursor HumaDutCsrIrq HumaDutReadRoute HumaDutIssueHistory HumaDutMatchPipeEdge HumaDutPipelineIssue.
From Huma Require Import HumaDutPipelineOccupancy HumaDutNpcDeepLdIqStage HumaDutNpcDeepLdIqReady HumaDutNpcDeepLdIqOcc HumaDutWbRobMask HumaDutGprPermitPins HumaDutGprPositiveMask HumaDutStq HumaDutRobFlags HumaDutReclaim HumaDutNpcBankCheck HumaDutResultCheck.
From Huma Require Import HumaDutNpcDeepLdIqLayout HumaDutNpcDeepLdIqActive HumaDutNpcDeepLdIqWrite
 HumaDutNpcDeepLdIqRead HumaDutNpcDeepLdIqOneHot HumaDutNpcDeepLdIqStay HumaDutNpcDeepLdIqPop
 HumaDutNpcDeepLdIqExclusive HumaDutNpcDeepLdIqOrder HumaDutNpcDeepLdIqAllocated HumaDutNpcDeepLdIqSingle
 HumaDutNpcDeepLdIqGrant HumaDutNpcDeepLdIqCurrent HumaDutNpcDeepLdIqEdge HumaDutNpcDeepLdIqFf
 HumaDutNpcDeepLdPulse HumaDutNpcDeepLdSample HumaDutNpcDeepLdLine HumaDutGprIqMask
 HumaDutWbRobRetained HumaDutGprOpIqPacket HumaDutMatchExtract.
Import Bus LoadLogic ReadZero NpcDeepLdIqLayout NpcDeepLdIqReady NpcDeepLdIqStage NpcDeepLdIqStay
  WbRobRetained NpcDeepLdIqEdge.
From Huma Require Import HumaDutNpcDeepLdIqHistory HumaDutNpcDeepLdIqCount HumaDutNpcDeepLdIqDispatch
 HumaDutNpcDeepLdIqTree HumaDutNpcDeepLdIqRoute HumaDutNpcDeepLdIqRequest
 HumaDutRobDoneEnqueue HumaDutRobDoneDispatch HumaDutWbRobEnqueue HumaDutStqWrite HumaDutMatchTree
 HumaDutLdOwnerOrigin HumaDutMatchDispatch HumaDutNpcDeepLdArrival HumaDutLdOwnerHistory HumaDutMatchPipeEdge.
Import NpcDeepLdIqHistory NpcDeepLdSample.
From Huma Require Import HumaDutNpcDeepLdIqOrigin HumaDutNpcDeepLdIntact HumaDutNpcDeepLdWindow HumaDutNpcDeepLdState HumaDutLdOwnerRead HumaDutWbRobTransition HumaDutWbRobFall HumaDutStqFastTypeQPlain HumaDutNpcDeepPartGeneration.
Import NpcDeepLdIqOrigin NpcDeepLdWindow NpcDeepLdIntact NpcDeepLdArrival.
From Huma Require Import HumaDutNpcDeepLdIqUnique HumaDutNpcDeepLifeWait HumaDutRobDoneGrant HumaDutCsrIrq HumaDutReadRoute.
From Huma Require Import HumaDutNpcDeepLdIqTagStep HumaDutNpcDeepLdIqLive HumaDutNpcDeepLdIqMaskPins
 HumaDutStqFastTypeQBClear HumaDutStqFastTypeQBTrace HumaDutStqFastTypeQBDispatch HumaDutStqFastTypeQBOr
 HumaDutStqFastTypeQBMatrix HumaDutRobDoneOffers HumaDutMatchFtqLogic HumaDutNpcDeepMaskBase.

From Huma Require Import HumaDutNpcDeepLdIqLifetime HumaDutNpcDeepLdArmed HumaDutExLoadAgUpdate HumaDutLdOwnerUpdate.
Import NpcDeepLdArmed.

From Huma Require Import HumaDutNpcDeepLdIqGuard HumaDutLdOwnerPins HumaDutStqUpdate
 HumaDutLdOwnerPaths HumaDutLdOwnerMux HumaDutLdOwnerEnable HumaDutLdOwnerWinner
 HumaDutLdOwnerMatrix HumaDutLdOwnerClass HumaDutLdOwnerMatrixRead HumaDutLdOwnerShift
 HumaDutLdOwnerRank HumaDutLdOwnerUnique HumaDutNpcDeepLdPosition HumaDutRobDoneTally.
Import Stq StqUpdate StqWrite LdOwnerPaths LdOwnerMux LdOwnerMatrix LdOwnerClass
 LdOwnerMatrixRead LdOwnerShift LdOwnerHistory NpcDeepLdIqGuard.

From Huma Require Import HumaDutNpcDeepLdIqSources HumaDutNpcDeepLdIqCard
 HumaDutArbMarks HumaDutStqDataForward HumaDutSqNextWaveCert HumaDutSqNextCert
 HumaDutExLoadAgSelect HumaDutRobDoneSend.

From Huma Require Import HumaDutNpcDeepLdIqForward HumaDutNpcDeepLdIqFit HumaDutExLoadMux
 HumaDutFtqPcIndex HumaDutMatchFtqLogic HumaDutPc.
Import LdOwnerRank.

From Huma Require Import HumaDutNpcDeepLdIqShift.
Module NpcDeepLdIqSelector.
Import NpcDeepLdIqShift.
Record row:=Row {idx:pin; cmp:pin; raw:pin; mid:pin; out:pin; dst:pin; blank:Z; pos:nat}.
Definition records:=[Row (Pin 220353 123 538) (Pin 220354 129 21) (Pin 220355 619 244) (Pin 220356 620 632) (Pin 220357 621 722) (Pin 220359 623 96) 365000 396;
 Row (Pin 220381 134 98) (Pin 220382 156 959) (Pin 220383 619 245) (Pin 220384 620 633) (Pin 220385 621 723) (Pin 220386 623 97) 365002 398;
 Row (Pin 220410 134 100) (Pin 220411 156 960) (Pin 220412 619 246) (Pin 220413 620 634) (Pin 220414 621 724) (Pin 220415 623 98) 365004 400;
 Row (Pin 220439 134 102) (Pin 220440 156 961) (Pin 220441 619 247) (Pin 220442 620 635) (Pin 220443 621 725) (Pin 220444 623 99) 365006 402;
 Row (Pin 220468 134 104) (Pin 220469 156 962) (Pin 220470 619 248) (Pin 220471 620 636) (Pin 220472 621 726) (Pin 220473 623 100) 365008 404;
 Row (Pin 220496 134 106) (Pin 220497 156 963) (Pin 220498 619 249) (Pin 220499 620 637) (Pin 220500 621 727) (Pin 220501 623 101) 365010 406;
 Row (Pin 220524 134 108) (Pin 220526 156 964) (Pin 220527 619 250) (Pin 220528 620 638) (Pin 220529 621 728) (Pin 220530 623 102) 365012 408;
 Row (Pin 220553 134 110) (Pin 220554 156 965) (Pin 220556 619 251) (Pin 220557 620 639) (Pin 220558 621 729) (Pin 220559 623 103) 365014 410].
Definition row_at_slot i:=nth i records (hd (Row zero zero zero zero zero zero 0 O) records).
Definition indices6:=[Tap 157716 6 None 384 1214;
 Tap 157796 6 None 417 194;
 Tap 157877 6 None 451 197;
 Tap 157957 6 None 473 317;
 Tap 158038 6 None 501 868;
 Tap 158121 6 None 518 1014;
 Tap 158201 6 None 540 450;
 Tap 158283 6 None 586 116].
Definition ports1:=[Tap 158211 64 (Some 63) 403 376;
 Tap 158129 64 (Some 63) 378 86;
 Tap 158047 64 (Some 63) 348 604;
 Tap 157966 64 (Some 63) 306 561;
 Tap 157886 64 (Some 63) 277 151;
 Tap 157806 64 (Some 63) 246 125;
 Tap 157725 64 (Some 63) 162 375;
 Tap 157646 64 (Some 63) 119 192].
Definition port_id st n:=nth n (map (Bus.pick st 6) indices6) 0.
Definition granted st n:=nth n (map (Bus.pick st 1) ports1) 0.
Definition bus w xs:=Select.tree_of w (map (tap_expr w) xs).
Definition arg i:=slice (acc i 7) 4 0 3.
Definition reverse a:=VExprUniOp VUniNeg (RV.resize 4 (join 4 3 (RV.lit 1 0) a)).
Definition shape i:=let r:=row_at_slot i in
 drives (idx r) 4 (reverse (arg i)) /\
 drives (cmp r) 1 (FtqPcIndex.bound (id (idx r)) 3) /\
 drives (raw r) 6 (access 6 (bus 6 indices6) (slice (idx r) 4 0 3)) /\
 drives (mid r) 6 (VExprCond (ref (cmp r)) (ref (raw r)) (node (blank r))) /\
 drives (out r) 6 (VExprCond (FtqPcIndex.upper (id (idx r)) 3) (ref (mid r)) (node (blank r+1))) /\
 input_at (blank r) 1 (pos r) /\ input_at (blank r+1) 1 (S (pos r)) /\
 drives (dst r) 6 (VExprCond (ref (NpcDeepLdIqRequest.fire i)) (ref (out r)) (RV.lit 6 0)) /\
 id (dst r)=NpcDeepLdIqTree.ldq i.
Lemma wired i:(i<8)%nat -> shape i.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat split|]);lia. Qed.
Lemma valid:Forall (Bus.proper 6) indices6 /\ Forall (Bus.proper 1) ports1.
Proof. split;do 8 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Lemma enabled:Forall (fun p=>drives (LdOwnerMatrix.reduce (fst p)) 1 (access 1 (bus 1 ports1) (arg (ordinal p)))) lanes.
Proof. do 8 (apply Forall_cons;[vm_compute;reflexivity|]);constructor. Qed.
End NpcDeepLdIqSelector.
