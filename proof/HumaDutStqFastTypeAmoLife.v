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
From Huma Require Import HumaDutGprOriginCommit HumaDutSqNextReplay HumaDutSqNextDispatch
 HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutMatchPipeEdge HumaDutMatchRoutes HumaDutMatchPath
 HumaDutMatchMux HumaDutMatchReplay HumaDutWbRobRest HumaDutWbRobCapture HumaDutStq
 HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutSqNextControl HumaDutSqNextPermit HumaDutMemReadyPermit
 HumaDutStqFastTypeOpen HumaDutStqFastTypeScPath HumaDutReclaim HumaDutCsrIrq HumaDutSqNextPins
 HumaDutLoadAddress HumaDutArbBus HumaDutStqTrace HumaDutReadRoute.
From Huma Require Import HumaDutStqFastTypeAmoPermit HumaDutSqNextWb HumaDutWbRobCommit HumaDutStq.
Module StqFastTypeAmoLife.
Import StqFastTypeAmoPermit SqNextControl.
Definition coallocated (s:nat->IFF) j i a :=
 let q:=StqTrace.qid (fst (s j)) i in
 exists t, (a<=t<j)%nat /\ fresh (fst (s t)) q=true.
Definition lifetime env (s:nat->IFF) j i :=
 let n:=RobPhysical.index (fst (s j)) i in
 exists a, RobHistory.continuous env s a j n /\ coallocated s j i a.
Lemma latest (s:nat->IFF) j a q :
 (a<j)%nat -> fresh (fst (s a)) q=true ->
 (forall t,(a<t<j)%nat -> flag (fst (s t)) PhysicalGuard.running=true) ->
 StqFastTypeOpen.lifetime s j q.
Proof.
 induction j as [|j IH];intros A F R;[lia|].
 destruct (fresh (fst (s j)) q) eqn:B.
 - exists j. split;[lia|]. split;[exact B|intros;lia].
 - assert (K:a<>j) by (intros ->;congruence).
   destruct (IH ltac:(lia) F (fun t T=>R t ltac:(lia))) as [k [Z [W V]]].
   exists k. split;[lia|]. split;[exact W|]. intros t T.
   destruct (Nat.eq_dec t j) as [->|D];[|apply V;lia].
   unfold SqNextWb.live. now rewrite (R j ltac:(lia)),B.
Qed.
Theorem active start env s j i :
 DutTrace.legal start env s j -> lifetime env s j i ->
 let q:=StqTrace.qid (fst (s j)) i in
 StqFastTypeOpen.lifetime s j q /\ ~MemReadyPermit.fired cancelled s j q.
Proof.
 intros L [a [[A [U _]] [t [T F]]]] q. fold q in F.
 split.
 - apply (latest s j t q ltac:(lia) F).
   intros r R. exact (WbRobCommit.running _ _ _ _ (WbRobRetained.prefix _ _ _ _ r L ltac:(lia))
     (proj1 (U r ltac:(lia)))).
 - intros [k [K [B V]]]. destruct (le_lt_dec k t).
   + specialize (V t ltac:(lia)). unfold SqNextWb.live in V. rewrite F,andb_false_r in V;discriminate.
   + unfold cancelled,Stq.flush in B. rewrite (proj1 (proj2 (U k ltac:(lia)))),andb_false_r in B;discriminate.
Qed.
Theorem allocated start env s j i :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 RobHistory.redirects env s j ->
 let n:=RobPhysical.index (fst (s j)) i in
 (forall a,RobHistory.continuous env s a j n -> RobHistory.allocated (fst (s a)) n ->
    coallocated s j i a) -> lifetime env s j i.
Proof.
 intros L E R n A. destruct (RobHistory.event_source _ _ _ _ _ L E R i (Nat.le_refl i)) as [a [B D]].
 exists a. exact (conj B (A a B D)).
Qed.
Definition contract env s j i :=
 let q:=StqTrace.qid (fst (s j)) i in
 SqNextPermit.owned s j i /\ lifetime env s j i /\ sources env s j q.
Theorem permit start env s j i :
 DutTrace.legal start env s j -> (i<8)%nat -> contract env s j i -> SqNextPermit.contract s j i.
Proof.
 intros L I (W & R & S0). destruct (active _ _ _ _ _ L R) as [A B].
 exact (StqFastTypeAmoPermit.permit _ _ _ _ _ L I (conj W (conj (conj A S0) B))).
Qed.
Theorem stores start env s j i x :
 DutTrace.legal start env s j -> (i<8)%nat -> StqProtocol.stores (LoadHistory.key x)=true ->
 SqNextPermit.owned s j i -> lifetime env s j i ->
 linked env s j (StqTrace.qid (fst (s j)) i) x -> SqNextPermit.contract s j i.
Proof.
 intros L I S0 W R B. exact (permit _ _ _ _ _ L I (conj W (conj R (instructions _ _ _ _ _ S0 B)))).
Qed.
End StqFastTypeAmoLife.
