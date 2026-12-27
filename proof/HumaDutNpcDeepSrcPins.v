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
From Huma Require Import HumaDutGprPermitTree.
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchReplay HumaDutGprPermitEval
 HumaDutMatchPath HumaDutMatchMux HumaDutGprCommit HumaDutWb.
From Huma Require Import HumaDutGprPermitFlow HumaDutGprPermitPins HumaDutGprPermit
 HumaDutMatchRoutes HumaDutGprOriginLink HumaDutReclaim HumaDutArbKill HumaDutCsrIrq.
Import GprPermitTree GprPermitFast GprPermitEval.
From Huma Require Import HumaDutGprPositiveMask.
From Huma Require Import HumaDutGprPositivePins.
From Huma Require Import HumaDutGprPositiveBit.
From Huma Require Import HumaDutGprPositiveOp.
From Huma Require Import HumaDutGprPositiveFields.
From Huma Require Import HumaDutGprOpPins HumaDutGprLastImmPins HumaDutStqFastTypeFlow.
From Huma Require Import HumaDutGprOpFlow HumaDutNpcDeepDecode HumaDutNpcDeepPins.
From Huma Require Import HumaDutNpcDeepVector HumaDutNpcDeepInverse HumaDutNpcDeepRaw
  HumaDutNpcDeepFlow HumaDutStqFastTypeTree HumaDutStqFastTypePins HumaDutStqFastTypeGate
  HumaDutStqFastTypeAlu HumaDutStqFastTypeLink HumaDutGprOriginMatch HumaDutNpcDeepFormats
  HumaDutNpcNextDirect HumaDutNpcNextIndirect HumaDutMatchRoutes HumaDutLoadHistory.
From Huma Require Import HumaDutNpcDeepSrcFlow HumaDutNpcDeepSrcLatch HumaDutNpcDeepIqTree HumaDutNpcDeepIqBranch.
Module NpcDeepSrcPins.
Import ReadZero NpcDeepIqBranch.
Record path := Path {en:link; sel:link; mid:link; pair:link; rdflag:link; unused:link}.
Definition routes:=[Path (L 235524 848 883) (L 276570 17 342) (L 276571 67 443) (L 276572 102 780) (L 235503 848 862) (L 366439 1 1835);
Path (L 235559 848 918) (L 276506 18 32) (L 276507 67 463) (L 276508 103 18) (L 235538 848 897) (L 366432 1 1828);
Path (L 235594 848 953) (L 276440 18 140) (L 276441 67 483) (L 276443 103 51) (L 235573 848 932) (L 366425 1 1821);
Path (L 235629 848 988) (L 276382 19 41) (L 276383 67 503) (L 276384 103 81) (L 235608 848 967) (L 366419 1 1815);
Path (L 235664 848 1023) (L 276321 19 149) (L 276322 67 523) (L 276323 103 108) (L 235643 848 1002) (L 366411 1 1807);
Path (L 235699 848 1058) (L 276259 20 56) (L 276260 67 543) (L 276261 103 132) (L 235678 848 1037) (L 366406 1 1802);
Path (L 235734 848 1093) (L 276211 20 164) (L 276212 67 563) (L 276213 103 153) (L 235713 848 1072) (L 366399 1 1795);
Path (L 235769 848 1128) (L 276154 21 69) (L 276155 67 581) (L 276156 103 169) (L 235748 848 1107) (L 366394 1 1790)].

Definition blank:=L 0 0 0.
Definition row i:=nth i routes (Path blank blank blank blank blank blank).
Definition wired i:=let p:=row i in let b:=lane i in
 id (en p)=NpcDeepSrcFlow.ren NpcDeepSrcFlow.Src i /\
 atwidth (en p) 1 /\ atwidth (rdflag p) 1 /\
 drives (sel p) 1 (VExprCond (op (jalr b)) (RV.lit 1 1) (op (en p))) /\
 drives (mid p) 1 (VExprCond (op (jump b)) (op (sel p)) (op (unused p))) /\
 input_at (id (unused p)) (ReadZero.page (unused p)) (idx (unused p)) /\
 drives (pair p) 2 (VExprCond (op (jump b)) (join 2 1 (RV.lit 1 0) (op (mid p)))
   (join 2 1 (op (rdflag p)) (op (en p)))) /\
 MatchExtract.seek (NpcDeepIqTree.bus i) 128 1=Some (id (pair p),0).
Lemma pins i : (i<8)%nat -> wired i.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat split;reflexivity|]);lia. Qed.
End NpcDeepSrcPins.
