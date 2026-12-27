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
From Huma Require Import HumaDutStqFastTypeTree HumaDutStqFastTypeGate.
From Huma Require Import HumaDutStqFastTypePins.
From Huma Require Import HumaDutGprPermitTree HumaDutGprPermitPins HumaDutGprPositivePins HumaDutGprPositiveMask HumaDutGprPositiveOp.
From Huma Require Import HumaDutGprPositiveFields HumaDutGprOpVector HumaDutGprPositiveBit HumaDutStqFastTypeEval.
Module GprOpPins.
Import StqFastTypeTree GprPositivePins.
Record pins:=Pins {pc:link; iw:link; muxed:link; f3:link; f7:link}.
Definition ports:=[
  Pins (L 135127 506 162) (L 135144 400 98) (L 134802 506 149) (L 135153 508 793) (L 135161 400 99);
  Pins (L 137636 506 186) (L 137644 401 28) (L 137289 506 173) (L 137645 508 802) (L 137646 401 29);
  Pins (L 140128 506 210) (L 140130 401 68) (L 139817 506 197) (L 140131 509 7) (L 140137 401 69);
  Pins (L 142632 506 234) (L 142650 401 108) (L 142336 506 221) (L 142657 509 16) (L 142665 401 109);
  Pins (L 145162 506 258) (L 145169 401 148) (L 144885 506 245) (L 145177 509 25) (L 145187 401 149);
  Pins (L 147719 507 10) (L 147723 401 188) (L 147408 506 269) (L 147727 509 34) (L 147735 401 189);
  Pins (L 150239 507 34) (L 150249 401 228) (L 149902 507 21) (L 150252 509 43) (L 150253 401 229);
  Pins (L 152743 507 58) (L 152747 401 268) (L 152397 507 45) (L 152748 509 52) (L 152749 401 269)].
Definition pin i:=nth i ports (hd (Pins (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0)) ports).
Definition repeat3 e:=join 3 2 e (join 2 1 e e).
Definition layout i :=
 let p:=pin i in let x:=StqFastTypePins.port i in let q:=queue x in let v:=bits x in let u:=op (valid x) in
 q=GprPermitTree.queue (GprPermitPins.port i) /\
 drives (pc p) 1 (band (tap_expr 1 (t (root v) 22 13)) u) /\
 drives (iw p) 1 (band (node 152380) u) /\
 drives (muxed p) 3 (VExprCond (tap_expr 1 (t (root v) 22 10)) (RV.lit 3 0) (piece q 23 3)) /\
 drives (f3 p) 3 (band (op (muxed p)) (repeat3 u)) /\
 drives (f7 p) 7 (band (piece q 36 7) (GprPositiveMask.spread7 u)).
Lemma verified i : (i<8)%nat -> layout i.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
End GprOpPins.
