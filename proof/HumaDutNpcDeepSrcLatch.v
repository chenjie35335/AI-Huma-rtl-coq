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
From Huma Require Import HumaDutNpcDeepSrcFlow HumaDutNpcDeepSrcRaw HumaDutNpcDeepBundle.
From Huma Require Import HumaDutPipelineDut.
Import PipelineDut.
Module NpcDeepSrcLatch.
Import MatchTree MatchExtract MatchPipe MatchDecodeBus NpcDeepSrcFlow.
Definition kind:=NpcDeepFlow.Kind.
Definition safe k b:=k=1 -> b=0.
Lemma raw_ok d st i : observed d st -> (i<8)%nat ->
 safe (slice st (single (NpcDeepFlow.raw kind i)) 5) (slice st (single (raw Src i)) 1).
Proof.
 intros H I. change (safe (slice st (single (NpcDeepFlow.raw kind i)) (NpcDeepFlow.length kind))
   (cut (word st (id (pin i))) 0 1)).
 rewrite (NpcDeepBundle.raw_field _ _ _ _ H I).
 change (safe (word st (StqFastTypeFlow.raw i)) (cut (word st (id (pin i))) 0 1)).
 rewrite <- (proj2 (StqFastTypeAlu.ids _ I)). intro K.
 rewrite (NpcDeepSrcRaw.jal _ _ _ H I K). reflexivity.
Qed.
Lemma zero : safe 0 0. Proof. intro C;discriminate C. Qed.
Lemma decoded start env s j i : DutTrace.legal start env s (S j) -> (i<8)%nat ->
 let st:=fst (s (S j)) in safe (NpcDeepFlow.db kind st i) (db Src st i).
Proof.
 intros L I. cbv zeta. pipeline_stage j L k Prev take_decode.
   rewrite (NpcDeepFlow.latchD _ _ _ _ _ kind L I),(latchD _ _ _ _ _ Src L I).
 pipeline_cases Prev j Hold zero.
 - pose proof (DutEdge.previous _ _ _ _ L) as P.
   destruct (Frame.at_edge _ _ _ _ P) as [d H]. exact (raw_ok _ _ _ H I).
 - exact (Hold eq_refl).
Qed.
Lemma sent start env s j i : DutTrace.legal start env s j -> (i<8)%nat ->
 safe (NpcDeepFlow.wb kind (fst (s j)) i) (wb Src (fst (s j)) i).
Proof.
 intros L I. pipeline_stage j L k Prev take_rename.
   rewrite (NpcDeepFlow.dispatch _ _ _ _ _ kind L I),(dispatch _ _ _ _ _ Src L I).
 pipeline_cases Prev j Hold zero.
 - exact (decoded _ _ _ _ _ L I).
 - specialize (Hold eq_refl).
   rewrite (NpcDeepFlow.latchR _ _ _ _ _ kind L I),(latchR _ _ _ _ _ Src L I).
   exact Hold.
Qed.
Theorem registered start env s j i : DutTrace.legal start env s (S j) -> (i<8)%nat ->
 safe (NpcDeepFlow.rb kind (fst (s (S j))) i) (rb Src (fst (s (S j))) i).
Proof.
 intros L I. rewrite (NpcDeepFlow.latchR _ _ _ _ _ kind L I),(latchR _ _ _ _ _ Src L I).
 exact (sent _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I).
Qed.
End NpcDeepSrcLatch.
