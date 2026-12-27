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
From Huma Require Import HumaDutStqFastTypeQOrigin HumaDutStqFastTypeQLink HumaDutNpcNextGates
 HumaDutNpcNextExpect HumaDutNpcNextCarry HumaDutNpcNextTable HumaDutNpcNextPort HumaDutWbRobCommit
 HumaDutSqNextWb HumaDutSqNextFields HumaDutSqNextEntries HumaDutStqFastTypeQEdge
 HumaDutRobDoneProgress.
From Huma Require Import HumaDutStqFastTypeQGrant HumaDutStqFastTypeQCursor HumaDutStqFastTypeQTag
 HumaDutStqFastTypeQPlain HumaDutStqFastTypeQRank HumaDutStqFastTypeQSend HumaDutStqCommit
 HumaDutNpc HumaDutLdEnable HumaDutSqNextGeneration.
From Huma Require Import HumaDutStqFastTypeQOpEdge HumaDutStqFastTypeQOpLink HumaDutStqFastTypeQOwned.
From Huma Require Import HumaDutLdOwnerClass HumaDutRobDoneOffers.
From Huma Require Import HumaDutStqFastTypeQOpClass.
From Huma Require Import HumaDutStqFastTypeQFree HumaDutMemReadyStore HumaDutMemReadyRing.


From Huma Require Import HumaDutStqArray HumaDutStqFastTypeQExact.
From Huma Require Import HumaDutStqFastTypeQIdLayout.
From Huma Require Import HumaDutStqFastTypeQIdentity HumaDutStqFastTypeQPins.
From Huma Require Import HumaDutStqFastTypeQIdCert HumaDutStqFastTypeQHit HumaDutStqFastTypeQReverse.
From Huma Require Import HumaDutStqFastTypeQOwners HumaDutRobDoneDispatch.
From Huma Require Import HumaDutStqFastTypeQRoom HumaDutRobDoneSend.
From Huma Require Import HumaDutStqFastTypeQIdMatrix.
From Huma Require HumaStoreChecker.

From Huma Require Import HumaDutSqNextWbPins HumaDutStqArray HumaDutStqRead HumaDutSqWbd HumaDutReadTree.
From Huma Require Import HumaDutStqFastTypeQPendingCheck.

From Huma Require Import HumaDutStqFastTypeQWbPort HumaDutStqFastTypeQPulse HumaDutStqFastTypeQPeek
 HumaDutStqFastTypeQValid.
From Huma Require Import HumaDutRobDoneRecovery HumaDutRobDoneCapacity.
From Huma Require Import HumaDutNpcNextPacket HumaDutNpcDeepLaunch HumaDutNpcDeepRelay
 HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextDispatch.

From Huma Require Import HumaDutStqFastTypeLink HumaDutRobDoneStep HumaDutRobDoneOrigin
 HumaDutRobDoneSpan HumaDutRobDoneOccupancy HumaDutSqPrefix.
From Huma Require Import HumaDutStqFastTypeQRing HumaDutWbRobIngress.
From Huma Require Import HumaDutStqFastTypeQREdge.
Module StqFastTypeQRAge.
Import RobOccupancy RobCapacity RobProgress StqFastTypeQRing.
Lemma place st n : valid st -> RobRecover.resident st n ->
 0<=age st n<Done.count st /\ idx st (age st n)=n.
Proof.
 intros V [_ [x [X R]]]. unfold valid in V.
 assert (T:idx st x=n) by (unfold idx;rewrite R;lia).
 rewrite <-T,relative by lia. auto.
Qed.
Lemma advance start env s t n :
 DutTrace.legal start env s (S t) -> DutTrace.signal (env t) reset_n_id 1 1 ->
 let st:=fst (s t) in let after:=fst (s (S t)) in
 flag st 89879=false -> RobRecover.resident after n ->
 edge st after /\ age st n=used st + age after n /\ 0<=age after n.
Proof.
 intros L R st after F U. pose proof (StqFastTypeQREdge.step _ _ _ _ L R F) as E.
 fold st after in E. split;[exact E|]. destruct E as [[M [V [B _]]] _].
 pose proof (proj1 (RobCapacity.on_trace _ _ _ _ L)) as Y. fold after in Y.
 destruct (place _ _ Y U) as [A I].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 assert (T:used st + Done.count after<=128).
 { destruct (flag st 57664) eqn:G.
   - rewrite (RobRecover.suspended d st H G). unfold valid in Y;lia.
   - pose proof (RobOccupancy.on_trace _ _ _ _ true L R) as X. fold st after in X.
     change (Done.count after = update st) in X.
     rewrite X,(proj1 (RobCapacity.step d st H V)). unfold next_count,bounded in *. rewrite F,G. lia. }
 split;[|lia]. assert (W:idx st (used st + age after n)=n).
 { unfold idx in *. now rewrite <- (RobOrigin.move st after _ M). }
 pose proof (relative st (used st + age after n) ltac:(unfold bounded in B;lia)) as V1. now rewrite W in V1.
Qed.
Lemma older start env s t n :
 DutTrace.legal start env s (S t) -> DutTrace.signal (env t) reset_n_id 1 1 ->
 let st:=fst (s t) in let after:=fst (s (S t)) in
 flag st 89879=false -> RobRecover.resident after n -> RobRecover.resident st n ->
 prefix after (age after n)=prefix st (age st n)-prefix st (used st).
Proof.
 intros L R st after F U T.
 destruct (advance _ _ _ _ _ L R F U) as [[E _] [A B]]. fold st after in E,A,B.
 pose proof (place _ _ (proj1 (proj2 E)) T). rewrite A. apply moved;auto;lia.
Qed.
Lemma tally d s t j b : observed d (fst (s t)) -> StqFastTypeQPlain.no_atomic s j -> (0<t<j)%nat ->
 (b<=8)%nat -> let st:=fst (s t) in
 RobTally.tally (fun k=>RobTally.take st k && (StqFastTypeQOrigin.kind st k=?6)) b=
 RobTally.tally (StqFastTypeQExact.accepted st) b.
Proof.
 intros H N T I st. induction b as [|b IH];[reflexivity|].
 cbn [RobTally.tally]. rewrite IH by lia. unfold StqFastTypeQExact.accepted.
 destruct (RobTally.take st b) eqn:K;[|reflexivity].
 assert (A:RobEnqueue.active st b) by (split;[lia|exact K]).
 pose proof (StqFastTypeQOpClass.request d st b H A) as Y.
 destruct (StqFastTypeQRank.req st b) eqn:R.
 - assert (W:StqFastTypeQOrigin.kind st b<>18) by exact (N t b T A R). apply Z.eqb_neq in W. rewrite W in Y.
   rewrite andb_false_l,orb_false_r in Y. now rewrite <-Y.
 - symmetry in Y. apply Bool.orb_false_iff in Y. now rewrite (proj1 Y).
Qed.
Theorem first start env s a j h b :
 DutTrace.legal start env s j -> StqFastTypeQPlain.no_atomic s j ->
 StqFastTypeQOwned.packet env s j h a b ->
 let st:=fst (s a) in let after:=fst (s (S a)) in let n:=RobPhysical.index (fst (s j)) h in
 prefix after (age after n)=prefix st (Done.count st)-prefix st (used st)+StqFastTypeQRank.rank st b.
Proof.
 intros L N [[A [C _]] [F [B [W _]]]] st after n. fold n in C,F,W. fold st in F,B,W.
 destruct (C a ltac:(lia)) as [R [G U]].
 pose proof (WbRobRetained.prefix _ _ _ _ (S a) L ltac:(lia)) as P.
 pose proof (DutEdge.previous _ _ _ _ P) as P0.
 pose proof (StqFastTypeQREdge.positive _ _ _ _ P0 R) as T.
 destruct (Frame.at_edge _ _ _ _ P0) as [d H].
 destruct (advance _ _ _ _ _ P R G U) as [E [M _]]. fold st after in E,M.
 pose proof (proj1 U) as I. rewrite (RobRetention.replaced _ _ I) in F.
 destruct (proj1 (RobAllocation.exact_lane d st H _ I) F) as [k [K X]].
 destruct (StqFastTypeQTag.identified d st k n H I K X) as [_ Y]. rewrite W in Y. injection Y as Y. subst k.
 destruct (RobEnqueue.position d st H b B) as [J Z0]. unfold RobEnqueue.target in Z0.
 assert (Q:idx st (Done.count st + RobEnqueue.rank st b)=n) by (unfold idx;rewrite <-Z0,X;lia).
 destruct (proj1 E) as [_ [V [D _]]]. unfold bounded in D. unfold valid in V.
 pose proof (relative st (Done.count st + RobEnqueue.rank st b) ltac:(lia)) as X1. rewrite Q in X1.
 replace (age after n) with (Done.count st-used st+RobEnqueue.rank st b) by lia.
 pose proof (proj1 B) as I1. rewrite (appended _ _ b E ltac:(lia)).
 rewrite <- (StqFastTypeQExact.prefix d st H b B). f_equal. exact (tally d s a j b H N ltac:(lia) ltac:(lia)).
Qed.
End StqFastTypeQRAge.
