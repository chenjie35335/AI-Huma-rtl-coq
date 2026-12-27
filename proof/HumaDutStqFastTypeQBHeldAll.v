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

From Huma Require Import HumaDutStqFastTypeQBHeldDivPacket HumaDutStqFastTypeQBHeldUnit1
 HumaDutStqFastTypeQBHeldUnit3 HumaDutStqFastTypeQBHeldSlow HumaDutExDiv HumaDutExDivBus
 HumaDutExDivTag HumaDutExDivWin HumaDutExDivSign HumaDutExDivLoad.

From Huma Require Import HumaDutStqFastTypeQBHeldLong HumaDutStqFastTypeQBHeldMulRoute0 HumaDutStqFastTypeQBHeldMulRoute2
 HumaDutCsrNormalSlotHistory HumaDutCsrNormalSlotMux HumaDutCsrNormalSlotGate HumaDutCsrPathRowCsr HumaDutCsrNormalIssue
 HumaDutCsrPathSerialLive HumaDutCsrPathDstSlot.
Module StqFastTypeQBHeldAll.
Import StqFastTypeQBHeldOneIssue StqFastTypeQBHeldDelivery StqFastTypeQBHeldSlow
 StqFastTypeQBHeldSelectAlu StqFastTypeQBHeldRelay StqFastTypeQBHeldLong.
Lemma extended init env s j u : DutTrace.legal init env s j -> (0<j)%nat ->
 slow (fst(s j)) u -> begins s j u.
Proof.
 intros L J S. destruct u as [|[|[|[|u]]]].
 - exact (StqFastTypeQBHeldMulRoute0.trace _ _ _ _ L J S).
 - exact (div0 _ _ _ _ L J S).
 - exact (StqFastTypeQBHeldMulRoute2.trace _ _ _ _ L J S).
 - exact (div1 _ _ _ _ L J S).
 - contradiction.
Qed.
Lemma csr init env s j : DutTrace.legal init env s j -> (0<j)%nat ->
 ~selected (fst(s j)) O -> ~slow (fst(s j)) O -> begins s j O.
Proof.
 intros L J X N. set (st:=fst(s j)) in *.
 assert (M:flag st 56672=false) by (destruct (flag st 56672) eqn:Q;[contradiction (N Q)|reflexivity]).
 assert (C:flag st 52768=true) by (destruct (flag st 52768) eqn:Q;[reflexivity|exfalso;apply X;split;[exact M|now left]]).
 assert (A:flag st 52753=false) by (destruct (flag st 52753) eqn:Q;[exfalso;apply X;split;[exact M|now right]|reflexivity]).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (CsrNormalSlotGate.live _ _ H C) as V.
 destruct (CsrPathRowCsr.past_issue _ _ _ _ L ltac:(lia) V) as [P [B Y]].
 pose proof (proj2 (CsrPathDstSlot.past _ _ _ _ L ltac:(lia) V)) as D.
 pose proof (CsrPathSerialLive.recent _ _ _ _ L V) as R.
 destruct (StqFastTypeQBHeldCsr.slot _ _ H C A M) as [I G]. unfold begins. cbv zeta. rewrite I,Y,G,D.
 set (q:=CsrNormalSlotHistory.last_load s j) in *.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ q L ltac:(lia))) as [e Z].
 pose proof (eq_trans (eq_sym (CsrNormalIssue.accepted _ _ Z)) B) as E.
 exists q. split;[|reflexivity]. split;[exact P|]. split;[exact (proj1 (proj1 (andb_true_iff _ _) E))|].
 split.
 - rewrite Z2Nat.id;[reflexivity|exact (proj1 (bitSlice_bounds 19 26 _))].
 - intros p U. exact (proj2 (proj2 (R p U))).
Qed.
Lemma origin init env s j u n :
 DutTrace.legal init env s j -> (0<j)%nat -> (u<6)%nat ->
 WbRob.enabled (fst(s j)) (win u)=true -> WbRob.rob_idx (fst(s j)) (win u)=Z.of_nat n ->
 exists k,start s j n u k /\ StqFastTypeQBHeldDest.dest (fst(s k)) u=WbRob.regtag (fst(s j)) (win u).
Proof.
 intros L J U E N. destruct (decide (fst(s j)) u) as [A|A].
 - destruct (launch _ _ _ _ _ _ L J U (conj E A) N) as (k&[K [F [X [_ [_ R]]]]]&Y).
   exists k. exact (conj (conj K (conj F (conj X R))) Y).
 - assert (B:begins s j u).
   { destruct u as [|[|[|[|u]]]].
     - destruct (flag (fst(s j)) 56672) eqn:Q;[exact (extended _ _ _ _ O L J Q)|].
       exact (csr _ _ _ _ L J A ltac:(unfold slow;congruence)).
     - apply (extended _ _ _ _ _ L J). unfold slow. destruct (flag (fst(s j)) 56811) eqn:Q;[reflexivity|contradiction (A Q)].
     - apply (extended _ _ _ _ _ L J). unfold slow. destruct (flag (fst(s j)) 56756) eqn:Q;[reflexivity|contradiction (A Q)].
     - apply (extended _ _ _ _ _ L J). unfold slow. destruct (flag (fst(s j)) 56890) eqn:Q;[reflexivity|contradiction (A Q)].
     - contradiction (A I). }
   unfold begins in B. cbv zeta in B. rewrite N,Nat2Z.id in B. exact B.
Qed.
Theorem issued init env s j u n :
 DutTrace.legal init env s j -> (0<j)%nat -> (u<6)%nat ->
 WbRob.enabled (fst(s j)) (win u)=true -> WbRob.rob_idx (fst(s j)) (win u)=Z.of_nat n ->
 valid s j n u -> exists k, emission s j n k u /\ (k<j)%nat /\
 StqFastTypeQBHeldDest.dest (fst(s k)) u=WbRob.regtag (fst(s j)) (win u).
Proof.
 intros L J U E N V.
 destruct (origin _ _ _ _ _ _ L J U E N) as (k&P&R).
 specialize (V _ P). destruct P as (K&A&B&_). exists k. split;[|exact (conj (proj2 K) R)].
 split;[lia|]. exact (conj U (conj A (conj B V))).
Qed.
End StqFastTypeQBHeldAll.
