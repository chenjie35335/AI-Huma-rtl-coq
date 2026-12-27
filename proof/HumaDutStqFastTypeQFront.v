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
From Huma Require Import HumaDutStqFastTypeQWait HumaDutStqFastTypeQOrigin HumaDutStqFastTypeQLink HumaDutNpcNextGates HumaDutNpcNextExpect HumaDutNpcNextCarry HumaDutNpcNextTable HumaDutNpcNextPort HumaDutWbRobCommit HumaDutSqNextWb HumaDutSqNextFields HumaDutSqNextEntries HumaDutStqFastTypeQEdge HumaDutRobDoneProgress.
From Huma Require Import HumaDutStqFastTypeQFall HumaDutStqFastTypeQSeen HumaDutStqFastTypeQIssue
 HumaDutStqFastTypeQGrant HumaDutStqFastTypeQAddress HumaDutStqFastTypeQDecoded HumaDutStqFastTypeQCursor
 HumaDutStqFastTypeQLife HumaDutStqFastTypeQTag HumaDutStqFastTypeQPlain HumaDutStqFastTypeQRank
 HumaDutStqFastTypeQSend HumaDutStqCommit HumaDutNpc HumaDutLdEnable HumaDutSqNextGeneration.
From Huma Require Import HumaDutStqFastTypeQOpEdge HumaDutStqFastTypeQOpLink HumaDutStqFastTypeQOwned.
From Huma Require Import HumaDutStqFastTypeQOpAccess HumaDutLdOwnerClass HumaDutRobDoneOffers.
From Huma Require Import HumaDutStqFastTypeQOpClass.
From Huma Require Import HumaDutStqFastTypeQReady HumaDutStqFastTypeQFree HumaDutMemReadyStore HumaDutMemReadyRing.
From Huma Require Import HumaDutStqFastTypeQSurvive HumaDutStqFastTypeQWalk.
From Huma Require Import HumaDutStqFastTypeQKeep HumaDutStqFastTypeQBalance.
From Huma Require Import HumaDutStqArray HumaDutStqFastTypeQAccount HumaDutStqFastTypeQExact.
From Huma Require Import HumaDutStqFastTypeQIdLayout.
From Huma Require Import HumaDutStqFastTypeQIdentity HumaDutStqFastTypeQPins.
From Huma Require Import HumaDutStqFastTypeQIdCert HumaDutStqFastTypeQHit HumaDutStqFastTypeQReverse.
From Huma Require Import HumaDutStqFastTypeQIdMux HumaDutStqFastTypeQOwners HumaDutRobDoneDispatch.
From Huma Require Import HumaDutStqFastTypeQRoom HumaDutRobDoneSend.
From Huma Require Import HumaDutStqFastTypeQIdUnique HumaDutStqFastTypeQIdMatrix.
From Huma Require HumaStoreChecker.
From Huma Require Import HumaDutStqFastTypeQIdOr.
From Huma Require Import HumaDutSqNextWbPins HumaDutStqArray HumaDutStqRead HumaDutSqWbd HumaDutReadTree.
From Huma Require Import HumaDutStqFastTypeQPendingCheck HumaDutStqFastTypeQPendingTools.
From Huma Require Import HumaDutStqFastTypeQPendingOne.
From Huma Require Import HumaDutStqFastTypeQPendingHistory HumaDutStqFastTypeQRewindHistory HumaDutStqFastTypeQRewind
 HumaDutStqFastTypeQWalk HumaDutStqFastTypeQWbPort HumaDutStqFastTypeQIdHistory HumaDutStqFastTypeQPulse HumaDutStqFastTypeQPeek
 HumaDutStqFastTypeQValid HumaDutStqFastTypeQVector.
From Huma Require Import HumaDutStqFastTypeQAck HumaDutStqFastTypeQBalance HumaDutRobDoneRecovery HumaDutRobDoneCapacity.
Module StqFastTypeQFront.
Import StqFastTypeQSeen StqFastTypeQOwned StqFastTypeQBalance.
Definition residents st :=
 forall p,0<=p<64 -> StqFastTypeQAck.open_entry st p ->
 StateNextLocal.in_window st (Z.to_nat (StqFastTypeQIdentity.stored st p)).
Theorem separation start env s a n :
 DutTrace.legal start env s a -> (0<a)%nat -> WbRobEdge.replaced (fst (s a)) n=true ->
 residents (fst (s a)) -> StqFastTypeQAck.separate (fst (s a)) n.
Proof.
 intros L J F R p Q X Y. destruct a as [|a];[lia|].
 specialize (R p Q X). rewrite Y,Nat2Z.id in R.
 assert (N:(n<128)%nat).
 { unfold StqFastTypeQIdentity.stored,StqTrace.ff in Y.
   pose proof (Z.mod_pos_bound (word (fst (s (S a))) (StqArray.base p+15)) (2^7) ltac:(lia)). lia. }
 apply (RobSurvivor.member _ _ N) in R as [x [I U]].
 destruct (RobCapacity.on_trace _ _ _ _ L) as [V C].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 rewrite (RobRetention.replaced _ _ N),(RobAllocation.occupied _ _ H _ _ V C N I U) in F. discriminate.
Qed.
Definition ready env (s:nat->IFF) j i :=
 forall h,(h<=i)%nat -> EdgeRetire.rob_valid (fst (s j)) h=1 ->
 forall a b, packet env s j h a b -> StqFastTypeQRank.req (fst (s a)) b=true ->
 let n:=RobPhysical.index (fst (s j)) h in let q:=StqFastTypeQIssue.index (fst (s a)) b in
 inventory s j h a b /\ isolated s a j n /\ intact s j a q /\ residents (fst (s a)).
Theorem owned start env s j i :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 RobHistory.redirects env s j -> CsrIrq.taken (fst (s j))=false ->
 StqFastTypeQPlain.no_atomic s j -> ready env s j i -> SqNextPermit.owned s j i.
Proof.
 intros L E R T A B h D S0. pose proof (StqFastTypeQOpClass.simple _ _ _ _ _ _ L E R A D S0) as K.
 destruct (selected _ _ _ _ _ _ L E R D) as (a & b & J & P).
 pose proof (DutEdge.previous _ _ _ _ L) as O.
 destruct (physical _ _ _ _ _ _ _ O P K) as [X [W _]].
 rewrite (StqFastTypeQOpClass.retired _ _ _ _ _ _ _ _ L E D P),andb_true_iff,Z.eqb_eq in S0.
 destruct (B h D (proj1 S0) a b P W) as (U&Z0&M&V).
 pose proof (proj1 P) as C. pose proof (proj1 (proj2 P)) as F. pose proof (proj1 (proj2 (proj2 P))) as Y.
 destruct (aligned _ _ _ _ _ _ _ _ O C Y W U M) as [G N].
 destruct (StqFastTypeQAck.found _ _ _ _ _ _ _ L E D T K C F Z0) as (k & p & J0 & S1 & H).
 pose proof (separation _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ a O ltac:(lia)) (proj1 J) F V) as V0.
 pose proof (StqFastTypeQAck.identify _ _ _ _ _ _ _ _ _ O P J0 W N V0 S1 H) as Z1.
 split;[exact (eq_trans X G)|]. rewrite X,<- Z1. apply (written _ _ _ _ _ _ _ _ O C J0 S1).
 rewrite Z1. apply (StqFastTypeQSurvive.kept _ _ _ _ _ _ O).
 - unfold StqFastTypeQIssue.index. apply Z.mod_pos_bound. lia.
 - exact (StqFastTypeQWalk.resident _ _ _ _ _ _ _ O C Y W N k (proj1 J0)).
Qed.
Theorem ordinary start env s j i :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 RobHistory.redirects env s j -> LdEnable.trap (fst (s j))=false ->
 StqProtocol.stores (LoadHistory.key (MatchReplay.dispatched s j i))=true ->
 StqFastTypeQPlain.no_atomic s j -> ready env s j i -> SqNextPermit.contract s j i.
Proof.
 intros L E R T S0 A B. exact (StqFastTypeQPlain.ordinary _ _ _ _ _ L E R T S0
   (owned _ _ _ _ _ L E R (proj1 (proj1 (orb_false_iff _ _) T)) A B) A).
Qed.
End StqFastTypeQFront.
