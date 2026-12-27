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
From Huma Require Import HumaDutGprPositiveFlow HumaDutStqFastTypeFault.
From Huma Require Import HumaDutGprPositiveReplay HumaDutGprAddr HumaDutRdPlan HumaDutRdLookup
 HumaDutRdDecode HumaDutNoWrite HumaDutUpper HumaDutResultRd HumaDutLoadDecode HumaDutUValue.
From Huma Require Import HumaDutGprPositiveLookup HumaDutGprOriginCommit HumaDutFetchLine
 HumaDutExLoadReplay HumaDutChecker HumaDutCapture0.
From Huma Require Import HumaDutGprPositiveAddress HumaDutStqFastTypePf HumaDutCsrEvent HumaDutGprSplit
 HumaDutGprData HumaDutGprTrace HumaDutRobMask.
From Huma Require Import HumaDutGprPositive HumaDutStqFastTypeRetire HumaDutLdEnable
 HumaDutLdStep HumaDutRdStep HumaDutExDivRoute HumaDutWbRobExplain HumaDutWbRobExecution
 HumaDutWbRobTransition HumaDutWbRobLoadFire HumaDutWbRobFall HumaDutWbRobNonzero
 HumaDutWbRobExclusive HumaDutWbRobPacket HumaDutWbRobCommit HumaDutWbRob
 HumaDutArbIssue HumaDutArbExec HumaDutArbInteger HumaDutArbProducer HumaDutArbKill.
From Huma Require Import HumaDutGprOpFlow HumaDutGprOpRaw HumaDutGprOpPins HumaDutGprLastImmRaw HumaDutGprLastImmPins
 HumaDutGprLastNormal HumaDutStqFastTypeTree HumaDutStqFastTypePins HumaDutStqFastTypeEval HumaDutStqFastTypeGate HumaDutExAlu.

From Huma Require Import HumaDutLoadHistory HumaDutStqFastTypeFlow HumaDutPc HumaDutCsrPathId HumaDutCsrPathFlow HumaDutCsrPathRaw HumaDutCsrPathField HumaDutCsrNormalImmediate HumaDutNpcDeepFormats HumaDutNpcDeepDecode HumaDutNpcDeepPins.
From Huma Require Import HumaDutCsrPathClassRaw HumaDutCsrPathRequest.
From Huma Require Import HumaDutPipelineDut HumaDutPipelineRob HumaDutCsrPathMark HumaDutCsrPathMarkDecode.
Import PipelineDut.
From Huma Require Import HumaDutCsrPathIqEnMark HumaDutCsrPathIqEnBit HumaDutNpcDeepSrcFlow.
Module CsrPathIqEnReplay.
Module Kd:=CsrPathFlow.
Import GprPositiveOp MatchPipe MatchDecodeBus MatchExtract GprOrigin GprOriginCert.
Module Fault := StqFastTypeFault.
Module En := NpcDeepSrcFlow.
Definition safe k f en := k=7 -> f=0 -> en=1.
Lemma raw_ok d st i : observed d st -> (i<8)%nat ->
  safe (slice st (single (Kd.raw Kd.Kind i)) 5) (slice st (Loc (queue_key i) 10) 1)
   (slice st (single (En.raw En.Src i)) 1).
Proof.
  intros H I K F. destruct (GprLastNormal.ids _ I) as [Q0 P0].
 set (r:=StqFastTypePins.port i) in *. set (q0:=StqFastTypeTree.queue r) in *.
 change (StqWrite.cut (word st (StqFastTypeFlow.raw i)) 0 5=7) in K.
 rewrite <-P0,StqWrite.cut_zero in K by lia.
 destruct (StqFastTypePins.each _ I) as (_&_&_&D&_).
 pose proof (proj1 (PhysicalPc.get d st H _ _ _ _ (width_of _ _ _ D))) as L.
 fold r in L. rewrite (Z.mod_small _ _ L) in K.

 pose proof (CsrPathIqEnMark.request _ _ H _ I K) as M.
 destruct (GprPermit.ids _ I) as [Q P].
 change (cut (word st (queue_key i)) 10 1=0) in F. rewrite <-Q in F.
 destruct (GprPositivePins.wires _ I) as [_ A]. unfold GprPositivePins.field in A. cbv zeta in A.
 repeat rewrite andb_true_iff in A. destruct A as [[[[[[[[[[[[V _] _] _] _] _] _] _] _] _] _] _] _].
 destruct (GprPermitPins.each _ I) as (U & _ & _ & T & _).
 pose proof (proj2 (piece_value _ _ H _ U 10 1 ltac:(lia) ltac:(lia) ltac:(lia))) as Y.
 change (pick st 1 (t (queue (GprPermitPins.port i)) 43 10)=0) in F. rewrite F in Y.
 pose proof (inv _ _ H _ _ false V Y) as W.
 pose proof (CsrPathIqEnBit.set _ _ H _ _ _ T (CsrPathIqEnBit.marked _ I) M) as Z.
 pose proof (GprPositiveBit.tap d st H _ _ 15 _ (GprPositiveBit.width _ _ T) ltac:(lia) ltac:(lia) Z) as X.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ true true (CsrPathIqEnBit.circuit _ I) X W) as R.
 change (cut (word st (id (En.pin i))) 0 1=1). unfold word. rewrite (proj2 (PhysicalGuard.field _ _ _ _ R)). reflexivity.
Qed.
Lemma zero : safe 0 0 0.
Proof. discriminate. Qed.
Lemma decoded_ok start env s j i : DutTrace.legal start env s (S j) -> (i<8)%nat ->
  let st:=fst (s (S j)) in safe (Kd.db Kd.Kind st i) (Fault.db st i) (En.db En.Src st i).
Proof.
 intros L I st. unfold st. clear st. pipeline_stage j L k Prev take_decode.
 rewrite (Kd.latchD _ _ _ _ _ Kd.Kind L I),(Fault.latchD _ _ _ _ _ L I),(En.latchD _ _ _ _ _ En.Src L I).
 pipeline_cases Prev j Hold zero.
 - pose proof (DutEdge.previous _ _ _ _ L) as P. destruct (Frame.at_edge _ _ _ _ P) as [d H]. exact (raw_ok _ _ _ H I).
 - exact (Hold eq_refl).
Qed.
Lemma sent start env s j i : DutTrace.legal start env s j -> (i<8)%nat ->
 let z:=word (fst (s j)) (in_key i) in safe (cut z 109 5) (cut z 8 1) (cut z 107 1).
Proof.
 intros L I. change (safe (Kd.wb Kd.Kind (fst(s j)) i) (Fault.wb (fst(s j)) i) (En.wb En.Src (fst(s j)) i)).
 pipeline_stage j L k Prev take_rename.
 rewrite (Kd.dispatch _ _ _ _ _ Kd.Kind L I),(Fault.dispatch _ _ _ _ _ L I),(En.dispatch _ _ _ _ _ En.Src L I).
 pipeline_cases Prev j Hold zero.
 - exact (decoded_ok _ _ _ _ _ L I).
 - specialize (Hold eq_refl).
   rewrite (Kd.latchR _ _ _ _ _ Kd.Kind L I),(Fault.latchR _ _ _ _ _ L I),(En.latchR _ _ _ _ _ En.Src L I).
   exact Hold.
Qed.
End CsrPathIqEnReplay.
