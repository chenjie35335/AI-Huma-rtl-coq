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
Module StqFastTypeQWalk.
Import StqFastTypeQStep StqFastTypeQFree StqFastTypeQClamp.
Definition protected_at st q :=
 pop st <= delta st q /\ (flag st 236994=true -> delta st q < kept st).
Definition track (s:nat->IFF) a j q :=
 MemReadyRing.count (fst (s a))<=64 /\
 forall t,(a<=t<j)%nat -> protected_at (fst (s t)) q.
Lemma one start env s t q :
 DutTrace.legal start env s (S t) -> DutTrace.signal (env t) reset_n_id 1 1 ->
 let st:=fst (s t) in let after:=fst (s (S t)) in flag st 89879=false ->
 MemReadyRing.count st<=64 -> delta st q<amount st -> protected_at st q ->
 MemReadyRing.count after<=64 /\ delta after q<MemReadyRing.count after /\
 delta after q=delta st q-pop st.
Proof.
 intros L R st after F C D [P T].
 pose proof (DutEdge.previous _ _ _ _ L) as O.
 destruct (Frame.at_edge _ _ _ _ O) as [d H].
 destruct (clamp _ _ H C F) as [M X]. fold st in M,X.
 assert (K:delta st q<kept st) by (destruct (flag st 236994) eqn:B;[apply T|rewrite X];auto).
 destruct (PhysicalPc.get _ _ H 279553 3 119 187 ltac:(vm_compute;auto)) as [U _].
 fold st in U. fold (pop st) in U.
 pose proof (WbRobCommit.running _ _ _ _ O R) as E. fold st in E.
 destruct (next _ _ _ _ L) as [Y Z0]. fold st after in Y,Z0. rewrite E in Y,Z0.
 rewrite Z.mod_small in Z0 by lia.
 assert (A:delta after q=delta st q-pop st).
 { unfold delta. rewrite Y.
   rewrite Zminus_mod_idemp_r.
   replace (q-(SqCursor.head st+pop st)) with (q-SqCursor.head st-pop st) by lia.
   rewrite <- (Zminus_mod_idemp_l (q-SqCursor.head st) (pop st) 64). apply Z.mod_small. unfold delta in *. lia. }
 lia.
Qed.
Theorem advance start env s j n a b :
 DutTrace.legal start env s j -> RobHistory.continuous env s a j n ->
 RobEnqueue.active (fst (s a)) b -> StqFastTypeQRank.req (fst (s a)) b=true ->
 let q:=StqFastTypeQIssue.index (fst (s a)) b in track s a j q ->
 forall t,(a<t<=j)%nat -> MemReadyRing.count (fst (s t))<=64 /\
 delta (fst (s t)) q<MemReadyRing.count (fst (s t)).
Proof.
 intros L [_ [R _]] A W q [B K] t. induction t as [|t IH];intro T;[lia|].
 destruct (R t ltac:(lia)) as [X [F _]].
 pose proof (WbRobRetained.prefix _ _ _ _ t L ltac:(lia)) as O.
 destruct (Frame.at_edge _ _ _ _ O) as [d H].
 assert (Y:MemReadyRing.count (fst (s t))<=64 /\ delta (fst (s t)) q<amount (fst (s t))).
 { destruct (Nat.eq_dec a t) as [J|J].
   - subst t. split;[exact B|]. unfold q,StqFastTypeQIssue.index,amount.
     pose proof (StqFastTypeQGrant.enough _ _ H _ A W) as V.
     rewrite (offset _ _ H B _ V). lia.
   - destruct (IH ltac:(lia)) as [C D]. split;[exact C|]. unfold amount.
     pose proof (RobTally.range (StqFastTypeQCursor.enabled (fst (s t))) 8%nat) as U.
     unfold StqFastTypeQCursor.total,StqFastTypeQCursor.count. lia. }
 destruct (one _ _ _ _ q (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) X F (proj1 Y) (proj2 Y)
    (K t ltac:(lia))) as [C [D _]]. exact (conj C D).
Qed.
Theorem resident start env s j n a b :
 DutTrace.legal start env s j -> RobHistory.continuous env s a j n ->
 RobEnqueue.active (fst (s a)) b -> StqFastTypeQRank.req (fst (s a)) b=true ->
 let q:=StqFastTypeQIssue.index (fst (s a)) b in track s a j q ->
 forall k,(a<k)%nat -> StqFastTypeQSurvive.resident s k j q.
Proof.
 intros L R A W q T k K t D.
 destruct (advance _ _ _ _ _ _ _ L R A W T t ltac:(lia)) as [X Y].
 split;[exact X|].
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ t L ltac:(lia))) as [d H].
 assert (Q:0<=q<64) by (unfold q,StqFastTypeQIssue.index;apply Z.mod_pos_bound;lia).
 rewrite (MemReadyRing.membership _ _ H q Q),Z.ltb_lt. exact Y.
Qed.
End StqFastTypeQWalk.
