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

From Huma Require Import HumaDutStqFastTypeQBHeldSerial HumaDutStqFastTypeQBHeldSlice HumaDutExMulWinner
 HumaDutStqFastTypeQBHeldSelectAlu HumaDutStqFastTypeQBHeldDelivery
 HumaDutCsrNormalSlotGate HumaDutCsrNormalSlotHistory HumaDutCsrNormalSlotMux HumaDutCsrPathRowCsr
 HumaDutCsrPathDstSlot HumaDutCsrPathResult HumaDutCsrPathSerialLive HumaDutMatchDecodeBus.
Module StqFastTypeQBHeldCsr.
Import StqFastTypeQBHeldDelivery StqFastTypeQBHeldSelectAlu CsrNormalSlotHistory.
Lemma powered init env s j w : DutTrace.legal init env s j ->
 WbRobPacket.sent (fst(s j)) w=true -> MatchDecodeBus.powered (env j)=true.
Proof.
 intros L S. unfold WbRobPacket.sent,WbRobPacket.allowed in S. rewrite !andb_true_iff in S.
 destruct (MatchDecodeBus.reset _ _ _ _ L) as [d [H R]].
 destruct S as [[[[Y _] _] _] _].
 unfold flag,word in Y. rewrite (proj2 (Retire.reset_path _ _ _ H R)) in Y.
 destruct (MatchDecodeBus.powered (env j));[reflexivity|discriminate].
Qed.
Lemma slot d st : observed d st ->
 flag st 52768=true -> flag st 52753=false -> flag st 56672=false ->
 WbRob.rob_idx st (win O)=word st 236694 /\ WbRob.regtag st (win O)=word st 236677.
Proof.
 intros H C A M. split;[|exact (CsrPathResult.tag _ _ H C A M)].
 change (StqWrite.cut (word st 53201) 101 7=word st 236694).
 rewrite (CsrPathResult.winner _ _ H C A M).
 exact (proj2 (proj2 (proj2 (StqFastTypeQBHeldSlice.project _ _ ExMulWinner.packet53200 101 7 236694 H
   ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;auto))))).
Qed.
Theorem response init env s j :
 DutTrace.legal init env s j -> let st:=fst(s j) in
 WbRobPacket.sent st (win O)=true -> flag st 56672=false -> ~selected st O ->
 long_unit s j (Z.to_nat (WbRob.rob_idx st (win O))) O (WbRob.regtag st (win O)).
Proof.
 intros L st S M X.
 assert (C:flag st 52768=true) by (destruct (flag st 52768) eqn:Q;[reflexivity|exfalso;apply X;split;[exact M|now left]]).
 assert (A:flag st 52753=false) by (destruct (flag st 52753) eqn:Q;[exfalso;apply X;split;[exact M|now right]|reflexivity]).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (CsrNormalSlotGate.live _ _ H C) as V.
 pose proof (proj1 (enabled _ _ _ _ _ L S)) as J.
 destruct (CsrPathRowCsr.past_issue _ _ _ _ L ltac:(lia) V) as [P [B Y]].
 pose proof (proj2 (CsrPathDstSlot.past _ _ _ _ L ltac:(lia) V)) as D.
 pose proof (CsrPathSerialLive.recent _ _ _ _ L V) as R.
 destruct (slot _ _ H C A M) as [I G]. unfold st. rewrite I,Y,G,D.
 exists (last_load s j). split.
 - exact (StqFastTypeQBHeldSerial.emitted _ _ _ _ _ L P B R (powered _ _ _ _ _ L S)).
 - split;[reflexivity|intros q Q;exact (proj2 (proj2 (R q Q)))].
Qed.
End StqFastTypeQBHeldCsr.
