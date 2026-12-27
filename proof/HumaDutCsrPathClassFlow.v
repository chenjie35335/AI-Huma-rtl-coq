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
From Huma Require Import HumaDutPipelineDut.
Import PipelineDut.
From Huma Require Import HumaDutPipelineTransport.
Module CsrPathClassFlow.
Import MatchPipe MatchDecodeBus MatchExtract CsrPathFlow.
Definition safe x k := k=7 -> CsrPathRequest.candidate x=true.
Lemma classify x : LoadHistory.opcode x=115 ->
 (Z.testbit (LoadHistory.funct3 x) 0 || Z.testbit (LoadHistory.funct3 x) 1)=true ->
 CsrPathRequest.candidate x=true.
Proof.
 intros O F. unfold CsrPathRequest.candidate,LoadHistory.key. rewrite O.
 assert (R:0<=LoadHistory.funct3 x<8) by exact (bitSlice_bounds 12 15 x).
 set (z:=LoadHistory.funct3 x) in *.
 assert (In z [0;1;2;3;4;5;6;7]) as V by (cbn;lia).
 destruct V as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];try discriminate;reflexivity.
Qed.
Lemma raw_ok d st i : observed d st -> (i<8)%nat ->
 safe (fst (fst (queued st i))) (slice st (single (raw Kind i)) 5).
Proof.
 intros H I K. destruct (GprLastNormal.ids _ I) as [Q P].
 set (r:=StqFastTypePins.port i) in *. set (q:=StqFastTypeTree.queue r) in *.
 change (StqWrite.cut (word st (StqFastTypeFlow.raw i)) 0 5=7) in K.
 rewrite <-P,StqWrite.cut_zero in K by lia.
 destruct (StqFastTypePins.each _ I) as (_&_&_&D&_).
 pose proof (proj1 (PhysicalPc.get d st H _ _ _ _ (width_of _ _ _ D))) as L.
 fold r in L. rewrite (Z.mod_small _ _ L) in K.
 destruct (CsrPathClassRaw.fields _ _ _ H I K) as [U C].
 change (CsrPathRequest.candidate (cut (word st (queue_key i)) 11 32)=true).
 rewrite <-Q. apply classify.
 - change (cut (bitSlice (word st (id q)) 11 (11+32)) 0 7=115).
   rewrite (nested _ 11 32 0 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). exact U.
 - assert (F: LoadHistory.funct3 (cut (word st (id q)) 11 32)=pick st 3 (t q 43 23)).
   { exact (nested (word st (id q)) 11 32 12 3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). }
   rewrite F. exact C.
Qed.
Lemma zero : safe 0 0.
Proof. intros X. discriminate. Qed.
Lemma sent start env s j i : DutTrace.legal start env s j -> (i<8)%nat ->
 let z:=word (fst (s j)) (in_key i) in safe (GprOriginMatch.insn z) (cut z 109 5).
Proof.
 exact (PipelineTransport.send 0 (fun st l=>slice st (single (raw Kind l)) 5)
   (db Kind) (rb Kind) (wb Kind) safe zero raw_ok
   (fun a e t k l=>latchD a e t k l Kind)
   (fun a e t k l=>latchR a e t k l Kind)
   (fun a e t k l=>dispatch a e t k l Kind) start env s j i).
Qed.
End CsrPathClassFlow.
