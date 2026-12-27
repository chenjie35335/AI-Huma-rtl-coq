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
Module StqFastTypeQAck.
Import StqFastTypeQFall StqFastTypeQPulse StqFastTypeQValid StqFastTypeQSeen.
Definition open_entry st p:=MemReadyStore.live st p=true /\ SqWbd.wbd st p=false.
Lemma actual start env s j n :
 DutTrace.legal start env s j -> (0<j)%nat -> (n<128)%nat -> memory (fst (s j)) n=true ->
 exists q, acknowledged (fst (s j)) n q /\ open_entry (fst (s j)) q.
Proof.
 intros L J N M. unfold memory in M. rewrite (equiv n N) in M.
 apply existsb_exists in M as [x [I W]].
 apply in_map_iff in I as [i [<- I]]. apply in_seq in I.
 assert (B:(i<3)%nat) by lia. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (select _ _ H i n B N W) as A. exists (target (fst (s j)) i).
 split.
 2:{ destruct (StqFastTypeQWbPort.selected _ _ H i B (proj1 (scheduled _ _ H _ B (proj1 A)))) as [X Y].
     split;[exact X|]. destruct (SqWbd.wbd (fst (s j)) (target (fst (s j)) i)) eqn:D;[|reflexivity].
       pose proof (StqFastTypeQPendingHistory.exclusive _ _ _ _ _ L ltac:(lia)
         (proj2 (scheduled _ _ H _ B (proj1 A))) D) as U.
       unfold StqFastTypeQPendingTools.pending in U. rewrite Y in U. discriminate. }
 split;[exact (proj2 (scheduled _ _ H _ B (proj1 A)))|].
 split;[rewrite <- (StqFastTypeQPeek.tag _ _ _ _ _ L B);exact (proj2 A)|].
 exact (StqFastTypeQVector.complete _ _ H _ _ B A).
Qed.
Theorem found start env s j i h a :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 (h<=i)%nat -> CsrIrq.taken (fst (s j))=false -> Npc.ty (fst (s j)) h=6 ->
 let n:=RobPhysical.index (fst (s j)) h in
 RobHistory.continuous env s a j n -> WbRobEdge.replaced (fst (s a)) n=true ->
 isolated s a j n -> exists k q,(a<k<j)%nat /\ source s k n q /\ open_entry (fst (s k)) q.
Proof.
 intros L E D T K n C F A.
 destruct (event _ _ _ _ _ _ _ L E D T K C F) as (k & B & W & X & [Y|Y]).
 - specialize (A k B (conj W X)). exact (False_rect _ (Bool.diff_true_false (eq_trans (eq_sym Y) A))).
 - destruct (RobPhysical.event _ _ _ _ _ L E) as [_ [_ [_ U]]].
   destruct (actual _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ k L ltac:(lia)) ltac:(lia) (proj1 (U h D)) Y) as [q [M Z0]].
   exists k,q. exact (conj B (conj (conj (conj W X) M) Z0)).
Qed.
Definition separate st n:=forall p,0<=p<64 -> open_entry st p -> StqFastTypeQIdentity.stored st p<>Z.of_nat n.
Lemma identify start env s j h a b k p :
 DutTrace.legal start env s j -> StqFastTypeQOwned.packet env s j h a b -> (a<k<j)%nat ->
 let n:=RobPhysical.index (fst (s j)) h in let st:=fst (s a) in
 StqFastTypeQRank.req st b=true -> StqFastTypeQWalk.track s a j (StqFastTypeQIssue.index st b) ->
 separate st n -> source s k n p -> open_entry (fst (s k)) p ->
 p=StqFastTypeQIssue.index st b.
Proof.
 intros L P K n st W U T [_ Y] [M Z0].
 destruct (StqFastTypeQIdHistory.origin _ _ _ _ _ _ _ _ _ L P K Y) as [[X _]|[X F]];[exact X|].
 exfalso. destruct P as [C [_ [A _]]]. refine (T p (proj1 Y) _ X).
 split.
 - exact (StqFastTypeQRewindHistory.older _ _ _ _ _ _ _ k p L C A W U ltac:(lia) (proj1 Y) F M).
 - destruct (SqWbd.wbd st p) eqn:E;[|reflexivity].
   rewrite (StqFastTypeQPendingHistory.sticky _ _ _ _ _ _ k p L C ltac:(lia) (proj1 Y) F E) in Z0. discriminate.
Qed.
End StqFastTypeQAck.
