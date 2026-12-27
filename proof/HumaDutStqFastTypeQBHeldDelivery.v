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
Module StqFastTypeQBHeldDelivery.
Import StqFastTypeQBHeldAccount StqFastTypeQBHeldOnceOrigin StqFastTypeQBHeldOnceSlot
 StqFastTypeQBHeldOnceEdge StqFastTypeQBHeldOnceWindow StateNextProducer
 StqFastTypeQBHeldRelay StqFastTypeQBHeldSelectAlu StqFastTypeQBHeldOneIssue.
Definition long_unit (s:nat->IFF) j n u a :=
 exists k, emission s j n k u /\ StqFastTypeQBHeldDest.dest (fst(s k)) u=a /\
   (forall q,(k<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true).
Definition writers (s:nat->IFF) j a :=
 forall u,(u<6)%nat -> WbRobPacket.sent (fst(s j)) (win u)=true ->
   WbRob.regtag (fst(s j)) (win u)=a ->
   let n:=Z.to_nat (WbRob.rob_idx (fst(s j)) (win u)) in
   (selected (fst(s j)) u -> recent s j n u) /\
   (~selected (fst(s j)) u -> long_unit s j n u a).
Lemma decide st u : {selected st u}+{~selected st u}.
Proof.
 unfold selected. destruct u as [|[|[|[|u]]]];try (left;exact I).
 - destruct (flag st 56672),(flag st 52768),(flag st 52753);intuition congruence.
 - destruct (flag st 56811);intuition congruence.
 - destruct (flag st 56756);intuition congruence.
 - destruct (flag st 56890);intuition congruence.
Qed.
Lemma enabled init env s j w :
 DutTrace.legal init env s j -> WbRobPacket.sent (fst(s j)) w=true ->
 (0<j)%nat /\ WbRob.enabled (fst(s j)) w=true.
Proof.
 intros L S. unfold WbRobPacket.sent,WbRobPacket.allowed in S. rewrite !andb_true_iff in S.
 destruct S as [[[[Y _] _] V] _]. split;[|exact V].
 destruct (StqFastTypeQBHeldFirst.cases _ _ _ _ L) as [R|[J _]];[|exact J].
 destruct (DutInput.at_edge _ _ _ _ L) as [d [H [A D]]].
 pose proof (proj2 (Retire.reset_path _ _ false H (eq_trans (A _ _ _ Retire.reset_row) (proj2 R)))) as X.
 unfold flag,word in Y. rewrite X in Y. discriminate.
Qed.
Lemma trace init env s j a : DutTrace.legal init env s j ->
 writers s j a -> delivery s j a.
Proof.
 intros L W n w l r [M [V N]] A.
 destruct (StqFastTypeQBHeldRelay.lookup _ _ _ M) as (u&U&->&E).
 destruct (enabled _ _ _ _ _ L V) as [J B].
 destruct (W _ U V A) as [P Q]. subst n.
 destruct (decide (fst(s j)) u) as [C|C].
 - destruct (StqFastTypeQBHeldRelay.issued _ _ _ _ _ u L J U (conj B C)
     (eq_sym (Z2Nat.id _ (proj1 (bitSlice_bounds 101 108 (word (fst(s j)) (id (WbRob.packet (win u)))))))) (P C))
     as (k&I&(_&_&_&_&_&F)&T).
   exists k,u. exact (conj E (conj I (conj (eq_trans T A) F))).
 - destruct (Q C) as (k&I&T). exists k,u. exact (conj E (conj I T)).
Qed.
Definition pending env s k a t :=
 (seed s k a \/ startup env s k a) /\ quiet s k t a /\
 (forall p,(Nat.pred k<=p<t)%nat -> writers s p a /\ waiting (fst(s p)) a /\ memory (fst(s p)) a) /\
 (forall p n,(Nat.pred k<=p<=S k /\ p<t)%nat -> has (fst(s k)) a n ->
  forall z,~mem_result (fst(s p)) n a z).
Theorem reduce init env s k a t :
 DutTrace.legal init env s t -> a<>0 -> pending env s k a t -> source env s k a t.
Proof.
 intros L N [A [Q [W F]]]. apply (StqFastTypeQBHeldRespond.reduce _ _ _ _ _ _ L N).
 split;[exact A|]. split;[exact Q|]. split;[|exact F].
 intros p P. destruct (W p P) as [D V]. exact (conj (trace _ _ _ _ _
   (WbRobRetained.prefix _ _ _ _ p L ltac:(lia)) D) V).
Qed.
End StqFastTypeQBHeldDelivery.
