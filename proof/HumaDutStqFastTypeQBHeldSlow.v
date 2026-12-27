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
From Huma Require Import HumaDutStq HumaDutStqUpdate HumaDutStqWrite HumaDutRobDoneTally HumaDutRobDoneOffers HumaDutRobDoneSend HumaDutRobDoneHead.
From Huma Require Import HumaDutGprIqCount HumaDutGprIqCompare HumaDutGprIqSelect HumaDutGprOpIqRoute
 HumaDutGprIqOneHot HumaDutGprIqHistory HumaDutGprIqLayout HumaDutGprIqStage HumaDutGprIqOrder
 HumaDutGprIqExclusive HumaDutGprIqActive HumaDutGprIqRequest HumaDutGprIqDispatch HumaDutGprIqGrant.
From Huma Require Import HumaDutCsrPathRowHistory HumaDutCsrPathRowLaunch HumaDutCsrPathRowRead HumaDutCsrPathRowDispatch
 HumaDutCsrPathDispatch HumaDutCsrPathIq HumaDutCsrPathIqFf HumaDutRobDoneDispatch HumaDutGprOpIqTree HumaDutGprOpIqPacket.
From Huma Require Import HumaDutCsrPathRowIssue HumaDutGprIqExclusive HumaDutMatchFtqEdge HumaDutPtwNextOneHot HumaDutGprIqOrder HumaDutGprIqOneHot HumaDutMatchFtqLogic HumaDutGprIqCapacity.

From Huma Require Import HumaDutStqFastTypeQBHeldOneIssue HumaDutStqFastTypeQBHeldDest
 HumaDutStqFastTypeQBHeldFirst HumaDutStqFastTypeQBHeldRespond HumaDutStqFastTypeQBHeldAccount
 HumaDutStqFastTypeQBHeldRelay HumaDutStqFastTypeQBHeldSelectAlu
 HumaDutStqFastTypeQBHeldOnceOrigin HumaDutStqFastTypeQBHeldOnceSlot
 HumaDutStateNextProducer HumaDutStqFastTypeQBHeldOnceWindow HumaDutStqFastTypeQBHeldOnceEdge.

From Huma Require Import HumaDutStqFastTypeQBHeldDelivery HumaDutStqFastTypeQBHeldCsr.
Module StqFastTypeQBHeldSlow.
Import StqFastTypeQBHeldAccount StqFastTypeQBHeldOnceOrigin StqFastTypeQBHeldOnceSlot
 StqFastTypeQBHeldOnceEdge StqFastTypeQBHeldOnceWindow StateNextProducer
 StqFastTypeQBHeldRelay StqFastTypeQBHeldSelectAlu StqFastTypeQBHeldDelivery.
Definition slow st u := match u with
 | O => flag st 56672=true | 1%nat=>flag st 56811=true
 | 2%nat=>flag st 56756=true | 3%nat=>flag st 56890=true
 | _=>False end.
Definition writers (s:nat->IFF) j a :=
 forall u,(u<6)%nat -> WbRobPacket.sent (fst(s j)) (win u)=true ->
   WbRob.regtag (fst(s j)) (win u)=a ->
   let n:=Z.to_nat (WbRob.rob_idx (fst(s j)) (win u)) in
   (selected (fst(s j)) u -> recent s j n u) /\
   (slow (fst(s j)) u -> long_unit s j n u a).
Lemma trace init env s j a : DutTrace.legal init env s j ->
 writers s j a -> StqFastTypeQBHeldDelivery.writers s j a.
Proof.
 intros L W u B V A. destruct (W _ B V A) as [P R]. split;[exact P|].
 intros N. destruct u as [|[|[|[|u]]]].
 - destruct (flag (fst(s j)) 56672) eqn:M.
   + exact (R M).
   + rewrite <-A. exact (StqFastTypeQBHeldCsr.response _ _ _ _ L V M N).
 - apply R. unfold slow. destruct (flag (fst(s j)) 56811) eqn:S;[reflexivity|contradiction (N S)].
 - apply R. unfold slow. destruct (flag (fst(s j)) 56756) eqn:S;[reflexivity|contradiction (N S)].
 - apply R. unfold slow. destruct (flag (fst(s j)) 56890) eqn:S;[reflexivity|contradiction (N S)].
 - contradiction (N I).
Qed.
Definition pending env s k a t :=
 (seed s k a \/ startup env s k a) /\ quiet s k t a /\
 (forall p,(Nat.pred k<=p<t)%nat -> writers s p a /\ waiting (fst(s p)) a /\ memory (fst(s p)) a) /\
 (forall p n,(Nat.pred k<=p<=S k /\ p<t)%nat -> has (fst(s k)) a n ->
  forall z,~mem_result (fst(s p)) n a z).
Theorem reduce init env s k a t :
 DutTrace.legal init env s t -> a<>0 -> pending env s k a t -> source env s k a t.
Proof.
 intros L N [A [Q [W F]]]. apply (StqFastTypeQBHeldDelivery.reduce _ _ _ _ _ _ L N).
 split;[exact A|]. split;[exact Q|]. split;[|exact F].
 intros p P. destruct (W p P) as [D V]. exact (conj (trace _ _ _ _ _
   (WbRobRetained.prefix _ _ _ _ p L ltac:(lia)) D) V).
Qed.
End StqFastTypeQBHeldSlow.
