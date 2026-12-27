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
Module StqFastTypeQBHeldLong.
Import StqFastTypeQBHeldAccount StqFastTypeQBHeldOnceOrigin StqFastTypeQBHeldOnceSlot
 StqFastTypeQBHeldOnceEdge StqFastTypeQBHeldOnceWindow StateNextProducer
 StqFastTypeQBHeldRelay StqFastTypeQBHeldSelectAlu StqFastTypeQBHeldDelivery
 StqFastTypeQBHeldOneIssue StqFastTypeQBHeldSlow.
Definition start (s:nat->IFF) j n u k :=
 (0<k<j)%nat /\ flag (fst(s k)) (CsrPathRowLaunch.emit u)=true /\
 CsrPathRowIssue.tag (fst(s k)) u=Z.of_nat n /\
 (forall q,(k<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true).
Definition valid s j n u :=
 forall k, start s j n u k -> CsrPathRowIssue.fresh s k u /\ WbRobRetained.unallocated s k j n.
Definition begins (s:nat->IFF) j u :=
 let st:=fst(s j) in exists k, start s j (Z.to_nat (WbRob.rob_idx st (win u))) u k /\
 StqFastTypeQBHeldDest.dest (fst(s k)) u=WbRob.regtag st (win u).
Lemma link s j u k q : (0<k<q /\ q<j)%nat ->
 flag (fst(s k)) (CsrPathRowLaunch.emit u)=true ->
 WbRob.rob_idx (fst(s j)) (win u)=CsrPathRowIssue.tag (fst(s k)) u ->
 WbRob.regtag (fst(s j)) (win u)=StqFastTypeQBHeldDest.dest (fst(s k)) u ->
 (forall x,(k<=x<q)%nat -> flag (fst(s x)) PhysicalGuard.running=true) ->
 (forall x,(q<=x<j)%nat -> flag (fst(s x)) PhysicalGuard.running=true) ->
 begins s j u.
Proof.
 intros K E X Y P R. exists k. split;[|exact (eq_sym Y)].
 split;[lia|]. split;[exact E|]. split.
 - rewrite Z2Nat.id;[exact (eq_sym X)|].
   exact (proj1 (bitSlice_bounds 101 108 (word (fst(s j)) (id (WbRob.packet (win u)))))).
 - intros x H. destruct (Nat.lt_ge_cases x q);[apply P|apply R];lia.
Qed.
Lemma div0 init env s j : DutTrace.legal init env s j -> (0<j)%nat ->
 slow (fst(s j)) 1 -> begins s j 1.
Proof.
 intros L J S.
 destruct (StqFastTypeQBHeldDivPacket.result _ _ _ _ _ _ _ _ _ L J ExDiv.checked0 ExDivTag.checked0
   ExDivBus.checked0 ExDivWin.checked0 S) as (q&Q&E&A&B&R).
 destruct (StqFastTypeQBHeldUnit1.launch _ _ _ _ (WbRobRetained.prefix _ _ _ _ q L ltac:(lia))
   (proj1 Q) E) as (k&K&F&C&D&P).
 exact (link s j 1%nat k q ltac:(lia) F (eq_trans A C) (eq_trans B D) P R).
Qed.
Lemma div1 init env s j : DutTrace.legal init env s j -> (0<j)%nat ->
 slow (fst(s j)) 3 -> begins s j 3.
Proof.
 intros L J S.
 destruct (StqFastTypeQBHeldDivPacket.result _ _ _ _ _ _ _ _ _ L J ExDiv.checked1 ExDivTag.checked1
   ExDivBus.checked1 ExDivWin.checked1 S) as (q&Q&E&A&B&R).
 destruct (StqFastTypeQBHeldUnit3.launch _ _ _ _ (WbRobRetained.prefix _ _ _ _ q L ltac:(lia))
   (proj1 Q) E) as (k&K&F&C&D&P).
 exact (link s j 3%nat k q ltac:(lia) F (eq_trans A C) (eq_trans B D) P R).
Qed.
Lemma arrive s j u : (u<6)%nat -> begins s j u ->
 let st:=fst(s j) in let n:=Z.to_nat (WbRob.rob_idx st (win u)) in
 valid s j n u -> long_unit s j n u (WbRob.regtag st (win u)).
Proof.
 intros U [k [P Q]] st n V. specialize (V k P). destruct P as (K&E&N&R).
 exists k. split;[|exact (conj Q R)]. split;[lia|]. exact (conj U (conj E (conj N V))).
Qed.
End StqFastTypeQBHeldLong.
