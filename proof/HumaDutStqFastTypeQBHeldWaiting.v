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
From Huma Require Import HumaDutStqFastTypeQBHeldArrival HumaDutStqFastTypeQBHeldDuo HumaDutStqFastTypeQBHeldPlace HumaDutStqFastTypeQBHeldOneIssue HumaDutStqFastTypeQBHeldSerial HumaDutStqFastTypeQBHeldRelay HumaDutStqFastTypeQBHeldSelectAlu HumaDutNpcDeepLifeWait HumaDutNpcDeepLifeWindow HumaDutRobDoneRecovery.

From Huma Require Import HumaDutStqFastTypeQBHeldBefore HumaDutStqFastTypeQBHeldAll HumaDutStqFastTypeQBHeldLong HumaDutStqFastTypeQBHeldDest.

From Huma Require Import HumaDutStqFastTypeQBHeldSpan HumaDutStqFastTypeQBHeldIntSafe HumaDutStqFastTypeQBUnited HumaDutStqFastTypeQPlain HumaDutRobDoneProgress HumaDutRobDoneCapacity HumaDutStqFastTypeQRing
 HumaDutStqFastTypeQBHeldDelivery HumaDutStqFastTypeQBHeldCsr HumaDutStqFastTypeQBHeldRespond HumaDutStqFastTypeQBHeldAccount HumaDutStqFastTypeQBHeldOnceEdge HumaDutStqFastTypeQBHeldOnceSlot HumaDutStqFastTypeQBHeldOnceOrigin HumaDutStqFastTypeQBHeldOnceWindow.
Module StqFastTypeQBHeldWaiting.
Import CsrPathRowIssue WbRobRetained StqFastTypeQBHeldOneIssue StqFastTypeQBHeldSelectAlu MatchDecodeBus StqFastTypeQBHeldBefore StqFastTypeQBHeldLong StqFastTypeQBHeldSpan StqFastTypeQBHeldAccount StqFastTypeQBHeldOnceEdge StqFastTypeQBHeldOnceSlot StqFastTypeQBHeldOnceOrigin StateNextProducer.
Definition complete (s:nat->IFF) j n u :=
 exists k,start s j n u k /\ StqFastTypeQBHeldDest.dest (fst(s k)) u=WbRob.regtag (fst(s j)) (win u) /\
 singular s j n u k /\ protected s j n k.
Definition covers (env:nat->State) s t :=
 StqFastTypeQPlain.no_atomic s t /\ StqFastTypeQBUnited.pending env s t /\ isolated env s t /\
 (forall n,(n<128)%nat -> StqFastTypeQBHeldBefore.issued s t n) /\
 forall j n u,(0<j<t)%nat -> (n<128)%nat -> (u<6)%nat ->
 WbRobPacket.sent (fst(s j)) (win u)=true -> WbRob.rob_idx (fst(s j)) (win u)=Z.of_nat n ->
 complete s j n u.
Lemma window init env s j n : DutTrace.legal init env s j -> (0<j)%nat ->
 RobRecover.live (fst(s j)) n -> StateNextLocal.in_window (fst(s j)) n.
Proof.
 intros L J [x [X Y]].
 assert (V:RobCapacity.valid (fst(s j))) by (destruct j;[lia|exact (proj1 (RobCapacity.on_trace _ _ _ _ L))]).
 unfold RobCapacity.valid in V. unfold StateNextLocal.in_window. rewrite <- Y.
 unfold RobProgress.address. rewrite Zminus_mod_idemp_l,Z.add_simpl_l,Z.mod_small by lia. lia.
Qed.
Lemma result init env s t j n w l r :
 DutTrace.legal init env s t -> covers env s t -> (j<t)%nat ->
 port (fst(s j)) n w l r ->
 (exists k u,nth_error (rev WbRob.mapping) u=Some (w,(l,r)) /\
  emission s j n k u /\ StqFastTypeQBHeldDest.dest (fst(s k)) u=WbRob.regtag (fst(s j)) w /\
  (forall q,(k<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true)) /\
 StateNextLocal.in_window (fst(s j)) n /\ RobIndex.phy_pending (fst(s j)) n<>0 /\ Z.testbit (RobIndex.phy_pending (fst(s j)) n) 0=true.
Proof.
 intros L [B [P [O [I C]]]] T A.
 pose proof (bounded _ _ _ _ _ A) as N. destruct A as [M [Z X]].
 destruct (StqFastTypeQBHeldRelay.lookup _ _ _ M) as [u [U [-> H]]].
 pose proof (prefix _ _ _ _ j L ltac:(lia)) as Lj.
 destruct (StqFastTypeQBHeldDelivery.enabled _ _ _ _ _ Lj Z) as [J E].
 assert (Y:WbRob.rob_idx (fst(s j)) (win u)=Z.of_nat n).
 { rewrite <- X,Z2Nat.id;[reflexivity|exact (proj1 (bitSlice_bounds 101 108 _))]. }
 destruct (C j n u ltac:(lia) N U Z Y) as (k&S0&D&F&R).
 pose proof S0 as [K [En [Idx Run]]].
 pose proof (prefix _ _ _ _ k L ltac:(lia)) as Lk.
 pose proof (power _ _ _ _ Lk (Run k ltac:(lia))) as Pow.
 assert (Q:forall p,(p<=t)%nat -> isolated env s p) by (intros p H0 a v b c A;apply O;lia).
 assert (W:forall p,(p<=t)%nat -> StqFastTypeQBHeldBefore.issued s p n) by (intros p H0 a v A;apply (I n N);lia).
 destruct (StqFastTypeQBHeldBefore.before init env s k u n Lk (proj1 K) U N En Idx Pow (Q k ltac:(lia))
    (StqFastTypeQBHeldIntSafe.safe init env s k n u Lk (proj1 K) N U En Idx
      ltac:(intros a i h;apply B;lia) ltac:(intros a h;apply P;lia)) (W k ltac:(lia))) as [Fr [Liv Pen]].
 destruct (span init env s j n u k Lj K N U S0 Fr Liv Pen (W j ltac:(lia)) (Q j ltac:(lia)) F R) as [Un V].
 destruct (V (StqFastTypeQBHeldCsr.powered _ _ _ _ _ Lj Z)) as [A G].
 split.
 - exists k,u. split;[exact H|]. split;[split;[lia|exact (conj U (conj En (conj Idx (conj Fr Un))))]|auto].
 - split;[exact (window _ _ _ _ _ Lj J A)|]. split;[|exact G]. intro ZZ. rewrite ZZ,Z.bits_0 in G. discriminate.
Qed.
Theorem writers init env s t j :
 DutTrace.legal init env s t -> covers env s t -> (j<t)%nat ->
 forall a,delivery s j a /\ waiting (fst(s j)) a.
Proof.
 intros L C T a. split.
 - intros n w l r P A. rewrite <-A. exact (proj1 (result _ _ _ _ _ _ _ _ _ L C T P)).
 - intros n z (w&l&r&M&V&Y&X&_).
   destruct (proj2 (result init env s t j n w l r L C T (conj M (conj V X)))) as [I [Q _]]. exact (conj I Q).
Qed.
Definition pending env s k a t :=
 (seed s k a \/ startup env s k a) /\ quiet s k t a /\
 (forall p,(Nat.pred k<=p<t)%nat -> memory (fst(s p)) a) /\
 (forall p n,(Nat.pred k<=p<=S k /\ p<t)%nat -> has (fst(s k)) a n ->
  forall z,~mem_result (fst(s p)) n a z).
Theorem reduce init env s k a t :
 DutTrace.legal init env s t -> covers env s t -> pending env s k a t ->
 StqFastTypeQBHeldRespond.pending env s k a t.
Proof.
 intros L C [A [Q [M F]]]. split;[exact A|]. split;[exact Q|]. split;[|exact F].
 intros p P. destruct (writers _ _ _ _ p L C (proj2 P) a) as [D W]. exact (conj D (conj W (M _ P))).
Qed.
End StqFastTypeQBHeldWaiting.
