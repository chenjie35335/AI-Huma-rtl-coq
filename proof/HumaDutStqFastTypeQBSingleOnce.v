From Huma Require Import HumaDutPipelineCell.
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
From Huma Require Import HumaDutStq HumaDutStqUpdate HumaDutStqWrite HumaDutRobDoneTally
 HumaDutNpcDeepPickCount HumaDutNpcDeepPickCompare HumaDutNpcDeepPickSelect HumaDutNpcDeepIqRoute HumaDutRobDoneOffers.
From Huma Require Import HumaDutNpcDeepBackLeast HumaDutNpcDeepPickOneHot HumaDutNpcDeepIqHistory HumaDutNpcDeepIqLayout HumaDutRobDoneExecute.
From Huma Require Import HumaDutNpcDeepBackGrant HumaDutNpcDeepIqStage.
From Huma Require Import HumaDutStqFastTypeQBSingleReady HumaDutStqFastTypeQBSingleFf HumaDutStqFastTypeQBSingleRead HumaDutMatchPipeEdge HumaDutRobDoneHead HumaDutNpcDeepLaunch HumaDutNpcNextOrigin.
From Huma Require Import HumaDutNpcDeepLifeWindow HumaDutRobDoneGrant.
From Huma Require Import HumaDutStqFastTypeQBSingleEmit HumaDutStqFastTypeQBSingleKill.
From Huma Require Import HumaDutIssueHistory.
From Huma Require Import HumaDutStqFastTypeAmoWire HumaDutStqFastTypeAmoCond HumaDutStqFastTypeAmoEdge HumaDutStqFastTypeAmoCause HumaDutStqFastTypeAmoIssue HumaDutStqFastTypeAmoTree HumaDutStqStaStage HumaDutStqFastTypeQBWidthHistory.
Module StqFastTypeQBSingleOnce.
Import StqFastTypeQBWidthHistory.
Import NpcDeepLifeWindow.
Import StqFastTypeQBSingleFf StqFastTypeQBSingleReady NpcDeepIqStage MatchDecodeBus.
Lemma previous init env s j i : DutTrace.legal init env s (S j) -> (i<64)%nat ->
 live (fst (s (S j))) i=true ->
 StqFastTypeAmoEdge.update (fst(s j)) i=false -> live (fst(s j)) i=true /\ flag (fst(s j)) (id (StqFastTypeQBSingleKill.held i))=true.
Proof.
 intros L I V A.
 destruct (PipelineCell.retained init env s j _ _ _ _ _ _ _ _ _
   L (proj1 (StqFastTypeAmoWire.wires _ I)) (ports _ I) V A) as [X [K Y]].
 exact (conj X K).
Qed.
Theorem once init env s t k p i q b m :
 DutTrace.legal init env s k -> (i<64)%nat -> wrote env s k i t m ->
 StqStaStage.member_port p ->
 StqFastTypeAmoTree.route (fst(s k)) (StqFastTypeAmoIssue.ports (StqFastTypeAmoCause.port p)) i ->
 (S(S t)<=q<k)%nat -> StqStaStage.member_port b -> StqWrite.flag_of (fst(s q)) (StqStaStage.advance b)=true ->
 StqFastTypeAmoTree.route (fst(s q)) (StqFastTypeAmoIssue.ports (StqFastTypeAmoCause.port b)) i -> False.
Proof.
 intros L I [[_ [_ [_ B]]] _] P R Q C E A.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (StqFastTypeQBSingleRead.current _ _ _ _ H (proj1 (StqFastTypeAmoCause.index _ P)) I R) as V.
 pose proof (IssueHistory.retained (DutTrace.legal init env s) (fun j=>live (fst(s j)) i)
   (fun j=>StqFastTypeAmoEdge.update (fst(s j)) i) (DutEdge.previous init env s)
   (fun j=>flag (fst(s j)) (id (StqFastTypeQBSingleKill.held i))=true)
   (fun j H=>previous _ _ _ j i H I) (S(S t)) k L (fun j J=>proj2 (B j J)) V q Q) as X.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ q L ltac:(lia))) as [e G].
 pose proof (StqFastTypeQBSingleKill.blocked _ _ _ G I (StqFastTypeQBSingleEmit.fired _ _ G b i C E I A)) as Y.
 congruence.
Qed.
End StqFastTypeQBSingleOnce.
