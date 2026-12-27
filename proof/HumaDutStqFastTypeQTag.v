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
From Huma Require Import HumaDutSqCursor HumaDutStqUpdate HumaDutSqNextCert HumaDutStqDataForward HumaDutArbMarks HumaDutStqDataPath HumaDutRobDoneTally.
Import Stq StqWrite.
From Huma Require Import HumaDutStqFastTypeQOrigin HumaDutStqFastTypeQLink HumaDutStqFastTypeQRank HumaDutStqFastTypeQGrant HumaDutStqFastTypeQCursor HumaDutStqFastTypeQDecoded HumaDutStqFastTypeQAddress HumaDutStqFastTypeQIssue HumaDutStqFastTypeAmoCause HumaDutStqFastTypeAmoPermit HumaDutStqFastTypeAmoLife HumaDutStqFastTypeAmoHistory HumaDutStqFastTypeAmoEdge HumaDutRobDoneEnqueue HumaDutStqFastTypeQLife HumaDutStqFastTypeStore HumaDutStqFastTypeNormal HumaDutLdEnable.
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutWbRobResident HumaDutRobDoneDispatch HumaDutRobDoneBank HumaDutStqFastTypeQEdge HumaDutSqNextEntries HumaDutSqNextFields.
Module StqFastTypeQTag.
Import StqFastTypeQOrigin StqFastTypeQLink StqFastTypeAmoPermit.
Definition owns (s:nat->IFF) j n t k :=
 RobDispatch.index (fst (s (S t))) k=Z.of_nat n /\
 WbRobRetained.unallocated s (S (S t)) j n.
Lemma identified d st k n : observed d st -> (n<128)%nat -> RobEnqueue.active st k ->
 RobDispatch.index st k=Z.of_nat n ->
 WbRobEdge.replaced st n=true /\ choice st n=Some k.
Proof.
 intros H N A X. rewrite (RobRetention.replaced _ _ N).
 split.
 - apply (proj2 (RobAllocation.exact_lane _ _ H _ N)). exists k. exact (conj A X).
 - apply (proj2 (RobAllocation.choice_hit _ _ H _ 8 k ltac:(lia))). split;[exact (proj1 A)|].
   apply (proj2 (RobAllocation.match_lane _ _ _)). split;[exact (proj2 A)|].
   rewrite X, Nat2Z.inj_mod. reflexivity.
Qed.
Theorem unique start env s j i a t k :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 let n:=RobPhysical.index (fst (s j)) i in
 RobHistory.continuous env s a j n -> WbRobEdge.replaced (fst (s a)) n=true ->
 (k<8)%nat -> origin env s j (StqTrace.qid (fst (s j)) i) t k -> owns s j n t k ->
 S t=a /\ choice (fst (s a)) n=Some k /\
 fst (SqNextReplay.selected s j i)=kind (fst (s (S t))) k.
Proof.
 intros L E n C F K U [X V]. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (StqFastTypeQPlain.cause _ _ _ _ _ _ _ P K U) as (B&A&_).
 destruct (RobPhysical.event _ _ _ _ _ L E) as [_ [_ [_ Z0]]].
 pose proof (proj1 (Z0 i (Nat.le_refl i))) as N. fold n in N.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S t) P ltac:(lia))) as [d H].
 destruct (identified _ _ _ _ H N A X) as [W Y].
 assert (D:S t=a).
 { destruct C as [J [_ R]]. destruct (Nat.lt_trichotomy (S t) a) as [G|[G|G]];[|exact G|].
   - specialize (V a ltac:(lia));congruence.
   - specialize (R (S t) ltac:(lia));congruence. }
 subst a. destruct (history _ _ _ _ _ _ P N C F) as [b [_ [T [_ M]]]].
 rewrite Y in T. injection T as <-. exact (conj eq_refl (conj Y M)).
Qed.
Definition relevant (s:nat->IFF) j i t k :=
 let n:=RobPhysical.index (fst (s j)) i in
 kind (fst (s (S t))) k <> 18 \/ owns s j n t k.
Definition generation env s j i :=
 forall t k,(k<8)%nat -> origin env s j (StqTrace.qid (fst (s j)) i) t k -> relevant s j i t k.
Definition resident env s j i :=
 let n:=RobPhysical.index (fst (s j)) i in
 forall t k,(k<8)%nat -> origin env s j (StqTrace.qid (fst (s j)) i) t k ->
 RobDispatch.index (fst (s (S t))) k=Z.of_nat n /\ WbRobResident.resident s t j n.
Theorem from_resident start env s j i :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 resident env s j i -> generation env s j i.
Proof.
 intros L E B t k K U. destruct (B t k K U) as [X Y].
 destruct (RobPhysical.event _ _ _ _ _ L E) as [_ [_ [_ Z0]]].
 right. split;[exact X|]. exact (WbRobResident.retained _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L)
   (proj1 (Z0 i (Nat.le_refl i))) Y).
Qed.
Theorem from_plain start env s j i :
 DutTrace.legal start env s j -> StqFastTypeQPlain.no_atomic s j -> generation env s j i.
Proof.
 intros L B t k K U. destruct (StqFastTypeQPlain.cause _ _ _ _ _ _ _ L K U) as (J&A&R&_).
 left. exact (B (S t) k ltac:(lia) A R).
Qed.
Theorem align start env s j i x :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 RobHistory.redirects env s j -> fst (SqNextReplay.selected s j i)=6 ->
 StqProtocol.stores (LoadHistory.key x)=true -> generation env s j i ->
 linked env s j (StqTrace.qid (fst (s j)) i) x.
Proof.
 intros L E R T S0 B t k K U.
 destruct (StqFastTypeQPlain.cause _ _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) K U) as (J&A&W&[D|D]&_).
 - rewrite (StqFastTypeStore.store_opcode _ S0).
   exact (StqFastTypeQIssue.opcode _ _ _ t k (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) K D).
 - destruct (B t k K U) as [N|Y];[contradiction|].
   destruct (RobHistory.event_source _ _ _ _ _ L E R i (Nat.le_refl i)) as [a [C [F _]]].
   pose proof (proj2 (proj2 (unique _ _ _ _ _ _ _ _ L E C F K U Y))) as V. congruence.
Qed.
Theorem stores start env s j i x :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 RobHistory.redirects env s j -> fst (SqNextReplay.selected s j i)=6 ->
 StqProtocol.stores (LoadHistory.key x)=true -> SqNextPermit.owned s j i ->
 generation env s j i -> SqNextPermit.contract s j i.
Proof.
 intros L E R K S0 W B. exact (StqFastTypeQLife.stores _ _ _ _ _ x L E R K S0 W
   (align _ _ _ _ _ _ L E R K S0 B)).
Qed.
End StqFastTypeQTag.
