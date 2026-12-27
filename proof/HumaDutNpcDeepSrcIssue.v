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
From Huma Require Import HumaDutNpcDeepSrcPins HumaDutNpcDeepSrcCircuit HumaDutNpcDeepSrcLatch
 HumaDutNpcDeepIqTree HumaDutNpcDeepIqHistory HumaDutNpcDeepIqFf HumaDutGprOpIqPacket HumaDutNpcDeepRelay HumaDutStq.
Module NpcDeepSrcIssue.
Import NpcDeepIqTree NpcDeepIqFf MatchExtract NpcDeepSrcPins.
Theorem trace init env s t m k l :
 DutTrace.legal init env s k ->
 (forall q,(S t<=q<k)%nat -> flag (fst(s q)) PhysicalGuard.running=true) ->
 NpcDeepIqHistory.path s t m k l ->
 let ty:=StqFastTypeLink.kind (word (fst (s t)) (MatchDecodeBus.in_key m)) in
 ty=1 \/ ty=2 ->
 NpcDeepRelay.src (fst(s k)) l=(ty=?2).
Proof.
 intros L P A ty J.
 pose proof (NpcDeepIqHistory.arrived _ _ _ _ _ _ _ L P A Src) as E.
 destruct A as (i&p&[T _]&M&_).
 pose proof (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) as U.
 destruct (Stq.on_trace _ _ _ _ U) as [d [H R]].
 pose proof (NpcDeepSrcCircuit.gates _ _ H m M R) as G.
 pose proof (NpcDeepSrcLatch.registered _ _ _ _ _ U M) as D.
 assert (Q:NpcDeepFlow.rb NpcDeepFlow.Kind (fst (s (S t))) m=ty)
  by exact (NpcDeepFlow.latchR _ _ _ _ _ NpcDeepFlow.Kind U M).
 specialize (G (eq_ind_r (fun x=>x=1 \/ x=2) J Q) D).
 rewrite Q in G.
 destruct (pins _ M) as (_&_&_&_&_&_&_&S).
 cbn [start width] in E. rewrite GprOpIqPacket.high in E by lia.
 pose proof (proj1 (wires _ M)) as W.
 pose proof (extract (fst(s (Datatypes.S t))) _ 128 1 _ _ (well_bus _ M) ltac:(lia) ltac:(lia) ltac:(lia) S) as B.
 rewrite <- G. exact (f_equal (fun x=>x=?1) (eq_trans E B)).
Qed.
End NpcDeepSrcIssue.
