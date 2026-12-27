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
From Huma Require Import HumaDutStqFastTypeQFall HumaDutStqFastTypeQPulse HumaDutStqFastTypeQValid HumaDutStqFastTypeQVector HumaDutStqFastTypeQPeek HumaDutNpc.
Module StqFastTypeQSeen.
Import StqFastTypeQFall StqFastTypeQPulse StqFastTypeQValid.
Definition acknowledged st n q := 0<=q<64 /\ StqTrace.ff st q 15 7=Z.of_nat n /\ SqNextWb.completed st q=true.
Lemma actual start env s j n :
 DutTrace.legal start env s j -> (n<128)%nat -> memory (fst (s j)) n=true ->
 exists q, acknowledged (fst (s j)) n q.
Proof.
 intros L N M. unfold memory in M. rewrite (equiv n N) in M.
 apply existsb_exists in M as [x [I W]].
 apply in_map_iff in I as [i [<- I]]. apply in_seq in I.
 assert (B:(i<3)%nat) by lia. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (select _ _ H i n B N W) as A. exists (target (fst (s j)) i).
 split;[exact (proj2 (scheduled _ _ H _ B (proj1 A)))|].
 split;[rewrite <- (StqFastTypeQPeek.tag _ _ _ _ _ L B);exact (proj2 A)|].
 exact (StqFastTypeQVector.complete _ _ H _ _ B A).
Qed.
Definition clearing (s:nat->IFF) k n:=
 wait (fst (s k)) n=true /\ wait (fst (s (S k))) n=false.
Definition source (s:nat->IFF) k n q:=clearing s k n /\ acknowledged (fst (s k)) n q.
Definition isolated (s:nat->IFF) a j n:=
 forall k, (a<k<j)%nat -> clearing s k n -> branch (fst (s k)) n=false.
Theorem found start env s j i h a :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 (h<=i)%nat -> CsrIrq.taken (fst (s j))=false -> Npc.ty (fst (s j)) h=6 ->
 let n:=RobPhysical.index (fst (s j)) h in
 RobHistory.continuous env s a j n -> WbRobEdge.replaced (fst (s a)) n=true ->
 isolated s a j n -> exists k q,(a<k<j)%nat /\ source s k n q.
Proof.
 intros L E D T K n C F A.
 destruct (event _ _ _ _ _ _ _ L E D T K C F) as (k & B & W & X & [Y|Y]).
 - specialize (A k B (conj W X)). exact (False_rect _ (Bool.diff_true_false (eq_trans (eq_sym Y) A))).
 - destruct (RobPhysical.event _ _ _ _ _ L E) as [_ [_ [_ U]]].
   destruct (actual _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ k L ltac:(lia)) (proj1 (U h D)) Y) as [q M].
   exists k,q. exact (conj B (conj (conj W X) M)).
Qed.
Definition survives (s:nat->IFF) k j q :=
 forall t,(k<=t<j)%nat -> SqNextControl.fresh (fst (s t)) q=false.
Lemma written start env s j n a k q :
 DutTrace.legal start env s j -> RobHistory.continuous env s a j n ->
 (a<k<j)%nat -> source s k n q -> survives s k j q ->
 SqNextPermit.written s j q=true.
Proof.
 intros L [_ [P _]] K [_ [_ [_ W]]] U.
 assert (D:SqNextPermit.seen SqNextWb.completed s j q=true).
 { apply MemReadyPermit.seen_iff. exists k. split;[lia|]. split;[exact W|].
   intros t B. unfold SqNextWb.live. rewrite (U _ B).
   rewrite (WbRobCommit.running _ _ _ _ (WbRobRetained.prefix _ _ _ _ t L ltac:(lia))
      (proj1 (P t ltac:(lia)))). reflexivity. }
 destruct j;[lia|exact D].
Qed.
End StqFastTypeQSeen.
