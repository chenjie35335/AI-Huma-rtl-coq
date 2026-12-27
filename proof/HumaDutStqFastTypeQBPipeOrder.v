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
From Huma Require Import HumaDutStqFastTypeQFront HumaDutNpcNextPacket HumaDutNpcDeepLaunch HumaDutNpcDeepRelay
 HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextDispatch.
From Huma Require Import HumaDutStqFastTypeQBranch.
From Huma Require Import HumaDutStqFastTypeQLaunch HumaDutStqFastTypeQNoA HumaDutStqFastTypeLink
 HumaDutRobDoneStep HumaDutRobDoneOrigin HumaDutRobDoneSpan HumaDutRobDoneOccupancy HumaDutSqPrefix.
From Huma Require Import HumaDutStqFastTypeQRing HumaDutWbRobIngress.
From Huma Require Import HumaDutStqFastTypeQREdge.
From Huma Require Import HumaDutStqFastTypeQRAge HumaDutStqFastTypeQCredit HumaStore HumaDutSqGates.
From Huma Require Import HumaDutStqFastTypeQRCursor HumaDutRobDoneSurvival.
From Huma Require Import HumaDutStqFastTypeQRInventory HumaDutStqFastTypeQStep HumaDutStqFastTypeQFree.
From Huma Require Import HumaDutStqFastTypeQRKeep.
From Huma Require Import HumaDutStqFastTypeQRReady HumaDutStqFastTypeQClamp HumaDutStqFastTypeQPop
 HumaDutStqFastTypeQCursor.
From Huma Require Import HumaDutStqFastTypeQRReset.
From Huma Require Import HumaDutStqFastTypeQRShift HumaDutRobDoneGrant.
From Huma Require Import HumaDutStqFastTypeQRFlush HumaDutIrqWindow.
From Huma Require Import HumaDutStqFastTypeQRRepair.
From Huma Require Import HumaDutStqFastTypeQRAll HumaDutStqFastTypeQIdentity HumaDutStqFastTypeQIdOr.
From Huma Require Import HumaDutStqFastTypeQRHit.
From Huma Require Import HumaDutStqFastTypeQRWindow.
From Huma Require Import HumaDutStqFastTypeQRMap.
From Huma Require Import HumaDutStqFastTypeQROpen.
From Huma Require Import HumaDutStqFastTypeQRProof HumaDutStqFastTypeQCutPrefix HumaDutRobDoneRoom.
From Huma Require Import HumaDutStqFastTypeQCutClamp HumaDutStqFastTypeQCutRotate.
From Huma Require Import HumaDutStqFastTypeQCutMap HumaDutStqFastTypeQCutWires HumaDutStqFastTypeQCutPath.
From Huma Require Import HumaDutStqFastTypeQCutMux.
From Huma Require Import HumaDutStqFastTypeQCutAgree.
From Huma Require Import HumaDutStqFastTypeQCutProof.
From Huma Require Import HumaDutStqFastTypeQCutTag HumaDutStqFastTypeQBDispatch HumaDutStqFastTypeQBClear HumaDutStqFastTypeQBCapture.
From Huma Require Import HumaDutStqFastTypeQBBirth .
From Huma Require Import HumaDutStqFastTypeQBTrace .
From Huma Require Import HumaDutStqFastTypeQBOrder .
From Huma Require Import HumaDutStqFastTypeQBSequence .
From Huma Require Import HumaDutStqFastTypeQBProtocol HumaDutStqFastTypeQBOrigin HumaDutStqFastTypeQBChronology HumaDutStqFastTypeQBTime HumaDutStqFastTypeQBPrefix.
From Huma Require Import HumaDutStqFastTypeQBDerived HumaDutStqFastTypeQBSpan HumaDutStqFastTypeQBNoKill HumaDutStqFastTypeQBNow HumaDutStqFastTypeQBNowEdge HumaDutStqFastTypeQBUnion HumaDutStqFastTypeQBSiblings.
From Huma Require Import HumaDutStqFastTypeQBKeep .
From Huma Require Import HumaDutStqFastTypeQBLife HumaDutStqFastTypeQBLaneOrder.
From Huma Require Import HumaDutStqFastTypeQBDispatchOrder HumaDutStqFastTypeQBSelection HumaDutStqFastTypeQBSlots.
From Huma Require Import HumaDutStqFastTypeQBGrantAt .
From Huma Require Import HumaDutStqFastTypeQBYounger HumaDutStqFastTypeQBCpEdge HumaDutStqFastTypeQBCpRead HumaDutStqFastTypeQBNonzero HumaDutStqFastTypeQBPositive.
From Huma Require Import HumaDutStqFastTypeQBCpStable .
From Huma Require Import HumaDutStqFastTypeQBCpOlder HumaDutNpcDeepTagOrder HumaDutWbRobEnqueue HumaDutRobDoneCapacity HumaDutRobDoneOccupancy HumaDutStqFastTypeQRAge HumaDutStqFastTypeQRing.
From Huma Require Import HumaDutStqFastTypeQBCpAge HumaDutStqFastTypeQBReleaseLive HumaDutStqFastTypeQBUnited HumaDutRobDoneCapacity.
From Huma Require Import HumaDutStqFastTypeQBReleaseSpan HumaDutStqFastTypeQBReleaseEvent HumaDutNpcDeepEpochUnique HumaDutNpcDeepPickAssignment HumaDutNpcDeepLifeGiven HumaDutNpcDeepJointAlive HumaDutNpcDeepJointLaunch HumaDutNpcDeepJointAll HumaDutRobDoneIssueData HumaDutNpcDeepTagQueue HumaDutStqFastTypeQBTagReplay.
From Huma Require Import HumaDutStqFastTypeQBReleaseQuiet HumaDutStqFastTypeQBRestoreRead HumaDutStqFastTypeQBCpOlder.
From Huma Require Import HumaDutStqFastTypeQBRestoreFresh HumaDutStqFastTypeQBCpAge HumaDutNpcDeepLifeWait.
From Huma Require Import HumaDutStqFastTypeQBRestorePrior HumaDutStqFastTypeQBPipeLive HumaDutStqFastTypeQBPaidBirth HumaDutNpcDeepLifeWait.
Module StqFastTypeQBPipeOrder.
Import StqFastTypeQBBirth StqFastTypeQBOrder MatchPipeEdge MatchDecodeBus
 StqFastTypeQBOrigin StqFastTypeQBTime StqFastTypeQBPrefix StqFastTypeQBChronology
 StqFastTypeQBCpOlder StqFastTypeQBKeep StqFastTypeQBCpAge StqFastTypeQBUnited StqFastTypeQBReleaseSpan.
Import StqFastTypeQBRestorePrior StqFastTypeQBNoKill StqFastTypeQBPipeLive StqFastTypeQBPaidBirth.
Theorem prior start env s x c d v b r k :
 DutTrace.legal start env s x -> RobHistory.redirects env s x -> grants env s (S x) ->
 NpcDeepJointAlive.windows env s x -> flag (fst (s x)) 236994=true ->
 branch env s x (slot (fst (s x))) c d ->
 (r<x)%nat -> (b<8)%nat -> rename_time env s c=Some v ->
 0<k<32 -> tag (fst (s r)) b k=true ->
 StqFastTypeQBNow.checkpoint (fst (s x)) k=true -> ~younger v d r b.
Proof.
 intros L D G W M B A I R K T Cp Y.
 pose proof (proj1 (proj1 B)) as C. pose proof (proj1 (proj2 B)) as H.
 pose proof (MatchPath.earlier _ _ _ _ c L ltac:(lia)) as LC.
 pose proof (StqFastTypeQREdge.positive _ _ _ _ LC
    (proj1 (proj1 (proj2 (proj1 B)) c ltac:(lia)))) as C0.
 destruct (dispatch _ _ _ _ _ LC C0 H) as (v1&V&V0&P&Z). rewrite R in V. inversion V;subst v1. clear V. rename R into V.
 destruct (StqFastTypeQBRestoreRead.back start env s x c d v k L (G x ltac:(lia)) M B V K Cp) as [Q J].
 assert (E:includes s v d k /\ StqFastTypeQBClear.cleared (fst (s v)) k=false).
 { pose proof (MatchPath.earlier _ _ _ _ v L ltac:(lia)) as LV.
   destruct (Frame.at_edge _ _ _ _ LV) as [e U].
   assert (F:forall i,(i<8)%nat -> tag (fst (s v)) i k=true -> StqFastTypeQBClear.cleared (fst (s v)) k=false).
   { intros i I0 T0. exact (StqFastTypeQBRestoreFresh.fresh _ _ _ _ _ _ LV
      ltac:(intros q O;apply D;lia) ltac:(intros q O;apply G;lia) ltac:(intros q O;apply W;lia)
      (NpcDeepLifeWait.power _ _ _ _ LV P) I0 K T0). }
   destruct J as [J|J];[|exact (conj (or_intror J) (F _ (proj1 H) J))].
   apply (proj1 (prefix U _ k (proj1 H) ltac:(lia))) in J. destruct J as [[N F0]|[i [X F0]]].
   - exact (conj (or_introl (or_introl N)) F0).
   - pose proof (proj1 H). exact (conj (or_introl (or_intror (ex_intro _ i (conj X F0)))) (F i ltac:(lia) F0)). }
 destruct E as [E E0].
 destruct Y as [Y|[Y Y0]].
 - exact (excludes start env s x _ c d v k r b L D ltac:(intros q O;apply G;lia)
     B V E ltac:(lia) ltac:(lia)
     ltac:(intros q O;destruct (Nat.eq_dec q v) as [->|Z0];[exact E0|apply Q;lia]) I T).
 - subst v. destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ r L ltac:(lia))) as [e U].
   destruct E as [[N|[i [X F0]]]|F0].
   + assert (T0:(0<r)%nat) by (destruct r;[rewrite (begin_reset _ _ _ _ L) in P;discriminate|lia]).
     rewrite (proj1 (StqFastTypeQBGrantAt.grant start env s r b k
      (MatchPath.earlier _ _ _ _ r L ltac:(lia)) T0 I ltac:(lia) T)) in N. discriminate.
   + pose proof (proj1 H). pose proof (StqFastTypeQBSelection.unique U i b k ltac:(lia) I ltac:(lia) F0 T). lia.
   + pose proof (StqFastTypeQBSelection.unique U d b k (proj1 H) I ltac:(lia) F0 T). lia.
Qed.

Lemma earliest (s:nat->IFF) r t :
 (forall x,(r<x<t)%nat -> flag (fst (s x)) 236994=false) \/
 exists x,(r<x<t)%nat /\ flag (fst (s x)) 236994=true /\
 (forall y,(r<y<x)%nat -> flag (fst (s y)) 236994=false).
Proof.
 induction t as [|t IH];[left;intros x X;lia|].
 destruct IH as [A|[x [X H]]];[|right;exists x;split;[lia|exact H]].
 destruct (Nat.lt_ge_cases r t) as [B|B];[|left;intros x X;lia].
 destruct (flag (fst (s t)) 236994) eqn:F;[right;exists t;auto|].
 left. intros x X. destruct (Nat.eq_dec x t) as [->|Y];[exact F|apply A;lia].
Qed.
Theorem deliver start env s j r b k t m u :
 DutTrace.legal start env s j -> RobHistory.redirects env s j -> grants env s j ->
 NpcDeepJointAlive.windows env s j -> (u<=j)%nat -> 0<k<32 ->
 allocation env s r b k -> spans env s r t k -> younger r b t m ->
 rename_time env s u=Some t -> RobEnqueue.active (fst (s u)) m ->
 arrival env s r b u.
Proof.
 intros L D G W U K [P [I [A T]]] V Y R O.
 pose proof (StqFastTypeQBTime.rename_bound _ _ _ _ R) as T0.
 pose proof (MatchPath.earlier _ _ _ _ u L U) as J.
 pose proof (StqFastTypeQBSpan.dispatch_safe _ _ _ _ _ _ J ltac:(lia) O R) as S0.
 assert (Z:forall q,(q<=t)%nat -> (forall y,(r<y<q)%nat -> flag (fst (s y)) 236994=false) ->
   safe env s r q).
 { intros q Q E y X. destruct (Nat.eq_dec r y) as [<-|N].
   - exact (conj P (conj (proj1 (proj2 A)) (proj1 (proj2 (proj2 A))))).
   - destruct (V y ltac:(lia)) as (B&F&_). exact (conj B (conj F (E y ltac:(lia)))). }
 destruct (earliest s r t) as [F|[x [X [M E]]]].
 - refine (before _ _ _ _ _ _ _ _ J I A _ Y R O).
   intros y H. destruct (Nat.lt_ge_cases y t);[apply (Z t ltac:(lia) F);lia|apply S0;lia].
 - destruct (V x X) as (P0&_&_&_&C).
   pose proof (MatchPath.earlier _ _ _ _ (S x) L ltac:(lia)) as LX.
   pose proof (DutEdge.previous _ _ _ _ LX) as L0.
   destruct (StqFastTypeQBBirth.origin _ _ _ _ LX (NpcDeepLifeWait.power _ _ _ _ L0 P0)
     ltac:(intros q Q;apply D;lia) M) as (c&d&B).
   pose proof (proj1 (proj1 B)) as C0. pose proof (proj1 (proj2 B)) as H.
   pose proof (MatchPath.earlier _ _ _ _ c L0 ltac:(lia)) as LC.
   pose proof (StqFastTypeQREdge.positive _ _ _ _ LC
     (proj1 (proj1 (proj2 (proj1 B)) c ltac:(lia)))) as C1.
   destruct (dispatch _ _ _ _ _ LC C1 H) as (v&BV&_).
   pose proof (prior _ _ _ _ c d v b r k L0 ltac:(intros q Q;apply D;lia)
     ltac:(intros q Q;apply G;lia) ltac:(intros q Q;apply W;lia) M B ltac:(lia) I BV K T (C M)) as N.
   destruct (Nat.eq_dec r v), (Nat.eq_dec b d).
   { subst v d. exists c. split;[lia|auto]. }
   all: assert (Y1:younger r b v d) by (unfold younger in *;lia);
     destruct (before _ _ _ _ _ _ _ _ LC I A
       ltac:(intros y Y2;apply (Z x ltac:(lia) E);lia) Y1 BV H) as [a [A0 A1]];
     exists a;split;[lia|exact A1].
Qed.
End StqFastTypeQBPipeOrder.
