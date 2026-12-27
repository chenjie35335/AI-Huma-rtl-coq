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
From Huma Require Import HumaDutPipelineDut.
Import PipelineDut.
From Huma Require Import HumaDutPipelineTransport.
From Huma Require Import HumaDutPipelineFault.
From Huma Require Import HumaDutCsrPathIqAmoRaw HumaDutStqFastTypeQIssue HumaDutStqFastTypeQOpClass HumaDutStqFastTypeQOpLink
 HumaDutStqFastTypeQPlain HumaDutStqFastTypeQOrigin HumaDutGprPositiveFlow HumaDutCsrPathIqRatWriter
 HumaDutCsrPathOldRelease HumaDutCsrPathOldLaunch HumaDutCsrPathOldLookup HumaDutRobDoneEnqueue HumaDutStqFastTypeQRank HumaDutStq.
Module CsrPathIqAmoTrace.
Import MatchPipe MatchDecodeBus MatchExtract GprOpFlow GprPositiveFlow.
Lemma dispatched init env s t i : DutTrace.legal init env s t -> (i<8)%nat ->
 wb Rd (fst(s t)) i=32 ->
 GprOpFlow.wb Kind (fst(s t)) i=18 /\ StqWrite.cut (GprOpFlow.wb Fn7 (fst(s t)) i) 2 5<>2.
Proof.
 refine (PipelineTransport.send (0,0,0)
   (fun st l=>(slice st (single (raw Rd l)) 6,slice st (single (GprOpFlow.raw Kind l)) 5,
     slice st (single (GprOpFlow.raw Fn7 l)) 7))
   (fun st l=>(db Rd st l,GprOpFlow.db Kind st l,GprOpFlow.db Fn7 st l))
   (fun st l=>(rb Rd st l,GprOpFlow.rb Kind st l,GprOpFlow.rb Fn7 st l))
   (fun st l=>(wb Rd st l,GprOpFlow.wb Kind st l,GprOpFlow.wb Fn7 st l))
   (fun _ p=>fst (fst p)=32 -> snd (fst p)=18 /\ StqWrite.cut (snd p) 2 5<>2)
   ltac:(discriminate) CsrPathIqAmoRaw.raw_ok _ _ _ init env s t i).
 - intros a e v k l L I. cbv zeta.
   rewrite (latchD _ _ _ _ _ Rd L I),(GprOpFlow.latchD _ _ _ _ _ Kind L I),(GprOpFlow.latchD _ _ _ _ _ Fn7 L I).
   destruct (powered (e k)),(take_decode (fst(v k)));reflexivity.
 - intros a e v k l L I. cbv zeta.
   rewrite (latchR _ _ _ _ _ Rd L I),(GprOpFlow.latchR _ _ _ _ _ Kind L I),(GprOpFlow.latchR _ _ _ _ _ Fn7 L I).
   reflexivity.
 - intros a e v k l L I. cbv zeta.
   rewrite (dispatch _ _ _ _ _ Rd L I),(GprOpFlow.dispatch _ _ _ _ _ Kind L I),(GprOpFlow.dispatch _ _ _ _ _ Fn7 L I).
   destruct (powered (e k)),(take_rename (fst(v k)));reflexivity.
Qed.
Theorem ordinary init env s j i t m p:
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 CsrPathOldRelease.launched env s j i t m p ->
 CsrPathOldLookup.rd (fst(s p)) m<>32.
Proof.
 intros L N [A [W _]] X. pose proof (proj1 (proj1 A)) as T.
 pose proof (proj1 (proj2 A)) as V. pose proof (proj1 V) as I.
 pose proof (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) as U.
 pose proof (DutEdge.previous _ _ _ _ U) as J.
 rewrite <- (CsrPathIqRatWriter.address _ _ _ _ _ _ J I W) in X.
 destruct (dispatched _ _ _ _ _ J I X) as [K F].
 destruct (Frame.at_edge _ _ _ _ U) as [d H].
 assert (Ty:StqFastTypeQOrigin.kind (fst(s(S t))) m=18)
   by (rewrite (StqFastTypeQIssue.rename _ _ _ _ _ U I);exact K).
 refine (N (S t) m ltac:(lia) V _ Ty).
 rewrite (StqFastTypeQOpClass.request _ _ _ H V),Ty.
 assert (Y:StqFastTypeQOpLink.lane (fst(s(S t))) m=GprOpFlow.wb Fn7 (fst(s t)) m).
 { destruct (DutEdge.at_edge _ _ _ _ U) as [z [G B]].
   destruct (GprOpFlow.layout Fn7 m I) as (_&_&_&_&_&_&R).
   pose proof (Capture.capture _ _ _ G B _ _ _ R) as O.
   rewrite (proj1 (proj2 (StqFastTypeQOpClass.wiring _ _ I))).
   assert (E:Stq.id (StqFastTypeQOpClass.fieldpin m)=GprOpFlow.ren Fn7 m) by (do 8 (destruct m;[reflexivity|]);lia).
   rewrite E. exact O. }
 rewrite Y,(proj2 (Z.eqb_neq _ _) F). reflexivity.
Qed.
End CsrPathIqAmoTrace.
