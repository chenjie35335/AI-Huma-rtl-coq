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
From Huma Require Import HumaDutStqFastTypeQSurvive.
From Huma Require Import HumaDutStqFastTypeQStep HumaDutStqFastTypeQHit.
From Huma Require Import HumaDutStqFastTypeQClamp.
From Huma Require Import HumaDutStqFastTypeQWalk.
From Huma Require Import HumaDutStqFastTypeQPop HumaStore.
From Huma Require Import HumaDutStqFastTypeQCredit.
Module StqFastTypeQBalance.
Import StqFastTypeQStep StqFastTypeQFree StqFastTypeQClamp StqFastTypeQCredit.
Fixpoint tally (s:nat->IFF) t :=
 match t with O=>0 | S u=>tally s u+gain (fst (s u)) end.
Definition due (s:nat->IFF) j h t:=tally s j-tally s t+SqCursor.count (fst (s j)) h.
Definition inventory (s:nat->IFF) j h a b :=
 let st:=fst (s a) in
 MemReadyRing.count st<=64 /\
 MemReadyRing.count st+StqFastTypeQRank.rank st b=SqCursor.committed st+due s j h a.
Definition intact (s:nat->IFF) j a q :=
 forall t,(a<=t<j)%nat -> let st:=fst (s t) in
 flag st 236994=true -> delta st q<kept st.
Lemma remaining s j h t : (t<=j)%nat -> 0<=due s j h t.
Proof.
 intro T. pose proof (SqCursor.bound (fst (s j)) h).
 assert (A:tally s t<=tally s j).
 { clear H. induction T;[lia|]. cbn [tally].
   pose proof (RobTally.range (accept_i (fst (s m))) 8%nat). unfold gain. lia. }
 unfold due. lia.
Qed.
Lemma decrease s j h t : due s j h t=gain (fst (s t))+due s j h (S t).
Proof. unfold due. cbn [tally]. lia. Qed.
Definition valid (s:nat->IFF) j h t q :=
 let st:=fst (s t) in
 MemReadyRing.count st<=64 /\ delta st q < amount st /\
 delta st q=SqCursor.committed st+due s j h t.
Lemma baseline start env s j h a b :
 DutTrace.legal start env s j -> (a<j)%nat ->
 RobEnqueue.active (fst (s a)) b -> StqFastTypeQRank.req (fst (s a)) b=true ->
 inventory s j h a b -> valid s j h a (StqFastTypeQIssue.index (fst (s a)) b).
Proof.
 intros L T A W [C D].
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ a L ltac:(lia))) as [d H].
 pose proof (StqFastTypeQGrant.enough _ _ H _ A W) as X.
 unfold valid, StqFastTypeQIssue.index,amount. rewrite (offset _ _ H C _ X). lia.
Qed.
Lemma pop_bound start env s j h t q :
 DutTrace.legal start env s t -> (t<=j)%nat -> valid s j h t q -> pop (fst (s t))<=delta (fst (s t)) q.
Proof.
 intros L T [_ [_ E]]. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (StqFastTypeQPop.limit _ _ H). pose proof (remaining s j h t T). lia.
Qed.
Lemma advance start env s j h t q :
 DutTrace.legal start env s (S t) -> DutTrace.signal (env t) reset_n_id 1 1 ->
 (t<j)%nat -> valid s j h t q -> let st:=fst (s t) in
 flag st 89879=false -> (flag st 236994=true -> delta st q<kept st) ->
 valid s j h (S t) q.
Proof.
 intros L R T V st F J. pose proof (DutEdge.previous _ _ _ _ L) as O.
 pose proof (pop_bound _ _ _ _ _ _ _ O (Nat.lt_le_incl _ _ T) V) as P.
 destruct V as [C [D E]]. fold st in C,D,E,P.
 destruct (StqFastTypeQWalk.one _ _ _ _ _ L R F C D (conj P J)) as [X [Y Z0]].
 pose proof (decrease s j h t) as B. fold st in B.
 pose proof (remaining s j h (S t) T) as G.
 pose proof (RobTally.range (accept_i st) 8%nat) as I. fold (gain st) in I.
 pose proof (Z.mod_pos_bound (q-SqCursor.head st) 64 ltac:(lia)) as M. fold (delta st q) in M.
 pose proof (StqFastTypeQCredit.next _ _ _ _ L ltac:(fold st;lia)) as N.
 cbv zeta in N. rewrite (WbRobCommit.running _ _ _ _ O R) in N. fold st in N. unfold credit in N.
 pose proof (RobTally.range (StqFastTypeQCursor.enabled (fst (s (S t)))) 8%nat) as U.
 unfold valid,amount,StqFastTypeQCursor.total,StqFastTypeQCursor.count. fold st in Z0. lia.
Qed.
Theorem aligned start env s j h n a b :
 DutTrace.legal start env s j -> RobHistory.continuous env s a j n ->
 RobEnqueue.active (fst (s a)) b -> StqFastTypeQRank.req (fst (s a)) b=true ->
 inventory s j h a b -> let q:=StqFastTypeQIssue.index (fst (s a)) b in
 intact s j a q -> q=SqCursor.position (fst (s j)) h /\ StqFastTypeQWalk.track s a j q.
Proof.
 intros L [T [F _]] A W I q J.
 assert (Y:forall t,(a<=t<=j)%nat -> valid s j h t q).
 { intros t [D U]. induction D as [|t D IH].
   - exact (baseline _ _ _ _ _ _ _ L T A W I).
   - destruct (F t ltac:(lia)) as [R [X _]].
     exact (advance _ _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S t) L U) R U
        (IH ltac:(lia)) X (J t ltac:(lia))). }
 split.
 - destruct (Y j ltac:(lia)) as [_ [_ C]].
   unfold due in C. rewrite Z.sub_diag,Z.add_0_l in C.
   unfold SqCursor.position,SqCursor.start. rewrite cursor_n_st. fold (SqCursor.count (fst (s j)) h).
   unfold ptr. rewrite <-C. unfold delta. rewrite Z.add_mod_idemp_r by lia.
   replace (SqCursor.head (fst (s j))+(q-SqCursor.head (fst (s j)))) with q by lia.
   symmetry. apply Z.mod_small. unfold q,StqFastTypeQIssue.index. apply Z.mod_pos_bound. lia.
 - split;[exact (proj1 I)|]. intros t B. split;[|exact (J t B)].
   exact (pop_bound _ _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ t L ltac:(lia)) (Nat.lt_le_incl _ _ (proj2 B))
      (Y t ltac:(lia))).
Qed.
End StqFastTypeQBalance.
