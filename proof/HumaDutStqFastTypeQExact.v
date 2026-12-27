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
From Huma Require Import HumaDutStqFastTypeQRoom HumaDutStqFastTypeQReverse.
Module StqFastTypeQExact.
Import StqFastTypeQCursor.
Definition accepted st i:=RobTally.take st i && StqFastTypeQRank.req st i.
Definition issued st:=RobTally.tally (accepted st) 8%nat.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma prefix i : RobEnqueue.active st i ->
 RobTally.tally (accepted st) i = StqFastTypeQRank.rank st i.
Proof.
 intro A. unfold StqFastTypeQRank.rank.
 enough (F:forall k,(k<=i)%nat -> RobTally.tally (accepted st) k=RobTally.tally (StqFastTypeQRank.req st) k)
  by (apply F;lia).
 intro k. induction k as [|k IH];intro K;[reflexivity|]. cbn [RobTally.tally]. rewrite IH by lia.
 unfold accepted. destruct (StqFastTypeQRank.req st k) eqn:W;[|now rewrite andb_false_r].
 rewrite (proj2 (StqFastTypeQGrant.before _ _ H i k A ltac:(lia) W)). reflexivity.
Qed.
Lemma requests i : (i<8)%nat -> (enabled st i=true <-> Z.of_nat i < issued st).
Proof.
 intro I. split.
 - intro V. destruct (StqFastTypeQRoom.issued _ _ H i I V) as (b&A&W&Y&F).
   rewrite <-Y,<-prefix by assumption. apply RobEnqueue.ordered;[exact (proj1 A)|].
   unfold accepted. rewrite W, (proj2 A). reflexivity.
 - intro X. destruct (RobEnqueue.onto (accepted st) 8%nat (Z.of_nat i) ltac:(unfold issued in *;lia)) as [b [D [E Y]]].
   apply andb_true_iff in E as [A W]. rewrite prefix in Y by (split;assumption).
   exact (StqFastTypeQGrant.enabled _ _ H _ _ (conj D A) W (eq_sym Y)).
Qed.
Lemma packed i : (i<=8)%nat -> count st i=Z.min (Z.of_nat i) (issued st).
Proof.
 pose proof (RobTally.range (accepted st) 8%nat) as R. fold (issued st) in R.
 induction i as [|i IH];intro I;[change (0=Z.min 0 (issued st));lia|].
 change (count st i + Z.b2z (enabled st i)=Z.min (Z.of_nat (S i)) (issued st)). rewrite IH by lia.
 destruct (enabled st i) eqn:X;cbn [Z.b2z].
 - apply (requests i ltac:(lia)) in X. lia.
 - assert (~Z.of_nat i<issued st) by (intro Y;apply (requests i ltac:(lia)) in Y;congruence). lia.
Qed.
Lemma number : total st=issued st.
Proof.
 unfold total. rewrite packed by lia. pose proof (RobTally.range (accepted st) 8%nat). unfold issued. lia.
Qed.
Definition writer q i := RobEnqueue.active st i /\ StqFastTypeQRank.req st i=true /\
 StqFastTypeQIssue.index st i=q.
Lemma unique q i k : writer q i -> writer q k -> i=k.
Proof.
 intros (A&W&P) (B&V&Y).
 assert (U:forall j, RobEnqueue.active st j -> StqFastTypeQIssue.index st j=q ->
    (q-start st) mod 64=StqFastTypeQRank.rank st j).
 { intros j J Z0. pose proof (proj1 J).
   pose proof (RobTally.range (StqFastTypeQRank.req st) j) as T. fold (StqFastTypeQRank.rank st j) in T.
   rewrite <-Z0. unfold StqFastTypeQIssue.index,Z.sub. rewrite Z.add_mod_idemp_l by lia.
   replace (start st+StqFastTypeQRank.rank st j+ -start st) with (StqFastTypeQRank.rank st j) by lia.
   apply Z.mod_small. lia. }
 pose proof (U _ A P). pose proof (U _ B Y). unfold StqFastTypeQRank.rank in *.
 destruct (Nat.lt_trichotomy i k) as [D|[D|D]];[pose proof (RobEnqueue.ordered _ _ _ D W)| |pose proof (RobEnqueue.ordered _ _ _ D V)];lia.
Qed.
Theorem every q : 0<=q<64 -> (SqNextControl.fresh st q=true <-> exists! i,writer q i).
Proof.
 intro Q. split.
 - intro X. destruct (StqFastTypeQReverse.selected _ _ H _ Q X) as (i&I&V&P).
   destruct (StqFastTypeQRoom.issued _ _ H i I V) as (b&A&W&Y&F).
   assert (U:writer q b).
   { refine (conj A (conj W _)). unfold StqFastTypeQIssue.index. rewrite Y.
     unfold StqFastTypeQReverse.pos in P. rewrite packed in P by lia.
     apply (requests _ I) in V. rewrite Z.min_l in P by lia. exact P. }
   exists b. exact (conj U (fun k T=>unique q b k U T)).
 - intros [b [[A [W P]] _]]. rewrite <-P.
   exact (assigned d st H _ (StqFastTypeQGrant.enough _ _ H _ A W)).
Qed.
End Logic.
End StqFastTypeQExact.
