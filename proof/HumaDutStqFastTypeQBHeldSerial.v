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
From Huma Require Import HumaDutGprPermitTree.
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchReplay HumaDutGprPermitEval
 HumaDutMatchPath HumaDutMatchMux HumaDutGprCommit HumaDutWb.
From Huma Require Import HumaDutGprPermitFlow HumaDutGprPermitPins HumaDutGprPermit
 HumaDutMatchRoutes HumaDutGprOriginLink HumaDutReclaim HumaDutArbKill HumaDutCsrIrq.
Import GprPermitTree GprPermitFast GprPermitEval.
From Huma Require Import HumaDutGprPositiveMask.
From Huma Require Import HumaDutGprPositivePins.
From Huma Require Import HumaDutGprPositiveBit.
From Huma Require Import HumaDutGprPositiveOp.
From Huma Require Import HumaDutGprPositiveFields.
From Huma Require Import HumaDutGprPositiveFlow HumaDutStqFastTypeFault.
From Huma Require Import HumaDutGprPositiveReplay HumaDutGprAddr HumaDutRdPlan HumaDutRdLookup
 HumaDutRdDecode HumaDutNoWrite HumaDutUpper HumaDutResultRd HumaDutLoadDecode HumaDutUValue.
From Huma Require Import HumaDutGprPositiveLookup HumaDutGprOriginCommit HumaDutFetchLine
 HumaDutExLoadReplay HumaDutChecker HumaDutCapture0.
From Huma Require Import HumaDutGprPositiveAddress HumaDutStqFastTypePf HumaDutCsrEvent HumaDutGprSplit
 HumaDutGprData HumaDutGprTrace HumaDutRobMask.
From Huma Require Import HumaDutGprPositive HumaDutStqFastTypeRetire HumaDutLdEnable
 HumaDutLdStep HumaDutRdStep HumaDutExDivRoute HumaDutWbRobExplain HumaDutWbRobExecution
 HumaDutWbRobTransition HumaDutWbRobLoadFire HumaDutWbRobFall HumaDutWbRobNonzero
 HumaDutWbRobExclusive HumaDutWbRobPacket HumaDutWbRobCommit HumaDutWbRob
 HumaDutArbIssue HumaDutArbExec HumaDutArbInteger HumaDutArbProducer HumaDutArbKill.
From Huma Require Import HumaDutStq HumaDutStqUpdate HumaDutStqWrite HumaDutRobDoneTally HumaDutRobDoneOffers HumaDutRobDoneSend HumaDutRobDoneHead.
From Huma Require Import HumaDutGprIqCount HumaDutGprIqCompare HumaDutGprIqSelect HumaDutGprOpIqRoute
 HumaDutGprIqOneHot HumaDutGprIqHistory HumaDutGprIqLayout HumaDutGprIqStage HumaDutGprIqOrder
 HumaDutGprIqExclusive HumaDutGprIqActive HumaDutGprIqRequest HumaDutGprIqDispatch HumaDutGprIqGrant.
From Huma Require Import HumaDutCsrPathRowHistory HumaDutCsrPathRowLaunch HumaDutCsrPathRowRead HumaDutCsrPathRowDispatch
 HumaDutCsrPathDispatch HumaDutCsrPathIq HumaDutCsrPathIqFf HumaDutRobDoneDispatch HumaDutGprOpIqTree HumaDutGprOpIqPacket.
From Huma Require Import HumaDutCsrPathRowIssue HumaDutGprIqExclusive HumaDutMatchFtqEdge HumaDutPtwNextOneHot HumaDutGprIqOrder HumaDutGprIqOneHot HumaDutMatchFtqLogic HumaDutGprIqCapacity.

From Huma Require Import HumaDutStqFastTypeQBHeldOneIssue HumaDutCsrNormalSlotMux HumaDutCsrNormalIssue
 HumaDutCsrPathSerialOwner HumaDutCsrPathSerialType HumaDutMatchDecodeBus HumaDutCsrPathResident.
Module StqFastTypeQBHeldSerial.
Import CsrPathRowHistory WbRobRetained CsrPathRowIssue StqFastTypeQBHeldOneIssue.
Lemma same_entry init env s k l t i u m : DutTrace.legal init env s k ->
 (l<6)%nat -> entry s t k l i -> entry s u k l m -> t=u.
Proof.
 intros L B [[K [I R]] [X P]] [[J [M T]] [Y Q]].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 rewrite (proj2 (GprIqOneHot.selected _ _ _ _ H B I P) m M) in Q.
 destruct (Nat.eqb_spec i m) as [->|N];[|discriminate].
 destruct (Nat.lt_trichotomy t u) as [Z|[Z|Z]];[|exact Z|].
 - rewrite (R (S u) ltac:(lia)) in Y;discriminate.
 - rewrite (T (S t) ltac:(lia)) in X;discriminate.
Qed.
Lemma current init env s j k n l t i :
 DutTrace.legal init env s j -> (0<k<=j)%nat -> (l<6)%nat -> entry s t k l i ->
 flag (fst(s k)) (CsrPathRowLaunch.emit l)=true -> tag (fst(s k)) l=Z.of_nat n ->
 unallocated s (S(S t)) j n -> emission s j n k l.
Proof.
 intros L K B A F N U. pose proof (proj1 (proj1 A)) as T.
 split;[exact K|]. split;[exact B|]. split;[exact F|]. split;[exact N|]. split.
 - unfold fresh. rewrite N,Nat2Z.id. intros u m M.
   destruct (same_entry _ _ _ _ _ _ _ _ _ (prefix _ _ _ _ k L (proj2 K)) B A M).
   intros q Q. apply U;lia.
 - intros q Q. apply U;lia.
Qed.
Lemma emitted init env s j k :
 DutTrace.legal init env s j -> (0<k<j)%nat ->
 CsrNormalSlotMux.load (fst(s k))=true -> (forall q,(k<=q<j)%nat -> running env s q) ->
 MatchDecodeBus.powered (env j)=true ->
 emission s j (Z.to_nat (tag (fst(s k)) O)) k O.
Proof.
 intros L J Load R P.
 pose proof (prefix _ _ _ _ k L ltac:(lia)) as Lk.
 destruct (Frame.at_edge _ _ _ _ Lk) as [d H].
 pose proof (eq_trans (eq_sym (CsrNormalIssue.accepted _ _ H)) Load) as E.
 pose proof (proj1 (proj1 (andb_true_iff _ _) E)) as F.
 destruct (CsrPathRowIssue.issued _ _ _ _ O Lk (proj1 J) ltac:(lia) F)
  as (t&m&[i [Y W]]&G&A&Z&Run).
 pose proof (proj1 (proj1 Y)) as T.
 destruct (CsrPathSerialType.sent _ _ _ t m k Lk ltac:(lia) (proj1 A)
    (fun q V=>proj2 (proj2 (Run q V))) G Load) as [X K].
 destruct (CsrPathSerialOwner.inserted _ _ _ _ _ (prefix _ _ _ _ _ Lk T) (Run (S t) ltac:(lia)) A X K)
   as (n&N&C&B&U).
 assert (S0:forall q,(S(S t)<=q<j)%nat -> running env s q).
 { intros q Q. destruct (Nat.lt_ge_cases q k);[apply Run|apply R];lia. }
 pose proof (proj2 (CsrPathSerialOwner.stable _ _ _ t _ n L ltac:(lia) N C S0 P)) as D.
 pose proof (eq_trans Z (proj2 U)) as V.
 rewrite V,Nat2Z.id. exact (current _ _ _ _ k _ O _ _ L ltac:(lia) ltac:(lia) Y F V D).
Qed.
End StqFastTypeQBHeldSerial.
