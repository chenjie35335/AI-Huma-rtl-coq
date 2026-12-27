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
From Huma Require Import HumaDutNpcDeepPickRequest HumaDutNpcDeepPickCircuit HumaDutNpcDeepPickCapacity
 HumaDutNpcDeepPickOneHot HumaDutNpcDeepPickOrder HumaDutNpcDeepIqLatest HumaDutNpcDeepIqLayout
 HumaDutNpcDeepIqHistory HumaDutMatchRobPath HumaDutNpcDeepInverse HumaDutNpcDeepFlow.
Module NpcDeepPickAssignment.
Import WbRobRetained NpcDeepIqLayout NpcDeepIqHistory.
Definition port st m:=Z.to_nat (NpcDeepPickRank.rank st m).
Definition path (s:nat->IFF) t m k l :=
 exists i, bound s t k i /\
   pick (fst(s(S t))) 1 (put i (port (fst(s(S t))) m))=1 /\
   pick (fst(s k)) 1 (take (idx l) i)=1.
Lemma table i : (i<8)%nat -> MatchRobPath.index (MatchDecodeBus.row i)=i.
Proof. intro I. do 8 (destruct i;[reflexivity|]);lia. Qed.
Lemma enqueued d st n i : observed d st -> (n<128)%nat -> (i<8)%nat ->
 WbRobEdge.replaced st n=true ->
 WbRobOrigin.choice st n=Some (MatchDecodeBus.row i) ->
 RobEnqueue.active st i.
Proof.
 intros H N I A C.
 destruct (proj1 (WbRobEnqueue.allocation d st n _ H N) (conj A C)) as (m&[X _]&Y).
 change (MatchDecodeBus.row i=MatchDecodeBus.row m) in Y.
 apply (f_equal MatchRobPath.index) in Y. rewrite (table _ I),(table _ (proj1 X)) in Y. now subst i.
Qed.
Lemma recover init env s j n t m k l :
 DutTrace.legal init env s j -> (n<128)%nat -> (k<=j)%nat ->
 (m<8)%nat -> NpcDeepIqLatest.route s j n t m ->
 NpcDeepInverse.branch (NpcDeepFlow.wb NpcDeepFlow.Kind (fst (s t)) m)=true ->
 path s t m k l -> NpcDeepIqHistory.path s t m k l.
Proof.
 intros L N K M [[T [A U]] C] Y (i&B&W&R).
 pose proof (proj1 (proj2 B)) as I.
 pose proof (prefix _ _ _ _ (S t) L ltac:(lia)) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ _ L K)) as [e G].
 pose proof (enqueued _ _ _ _ H N M A C) as E.
 assert (F:StqWrite.flag_of (fst(s (S t))) (NpcDeepPickRequest.fire m)=true).
 { rewrite (NpcDeepPickCircuit.requested _ _ _ H M),
    (NpcDeepFlow.latchR _ _ _ _ _ NpcDeepFlow.Kind P M). exact Y. }
 pose proof (NpcDeepPickCapacity.fits _ _ H _ E F) as J.
 set (st:=fst (s (S t))) in *.
 pose proof (proj1 (RobTally.range (NpcDeepPickRank.req st) m)) as V.
 pose proof (NpcDeepPickRequest.selected d st H m _ E F J (eq_sym (Z2Nat.id _ V))) as O.
 exists i,(port st m). split;[exact B|]. split;[exact M|].
 exact (conj O (conj (NpcDeepPickOrder.selected _ _ H _ _ I J W)
   (NpcDeepPickOneHot.selected _ _ _ _ G (idxBound l) I R))).
Qed.
End NpcDeepPickAssignment.
