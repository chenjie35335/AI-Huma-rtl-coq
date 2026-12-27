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

From Huma Require Import HumaDutStqFastTypeQBHeldOneIssue HumaDutGprOpSource HumaDutGprOpIq
 HumaDutWbRobOwned HumaDutWbRobOwner HumaDutWbRobTagTrace HumaDutMatchDecodeBus.
Module StqFastTypeQBHeldDest.
Import ReadZero MatchTree MatchExtract GprOpIqPacket GprOpIqTree GprOpSource WbRobRetained.
Lemma read init env s t m j l :
 DutTrace.legal init env s (S t) -> (m<8)%nat ->
 GprOpIq.arrived s t m j (GprIqLayout.arg l) ->
 StqWrite.cut (word (fst(s j)) (GprIqLayout.arg l)) 158 7=WbRobOwned.rename s t m.
Proof.
 intros L I (p&O&_&_&_&T).
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H Y]].
 destruct (Frame.at_edge _ _ _ _ L) as [a A].
 pose proof (Capture.capture _ _ _ H Y _ _ _ (proj1 (metadata _ I))) as U.
 change (word (fst(s(S t))) (tag m)=WbRobOwned.rename s t m) in U.
 rewrite (GprOpIqRoute.forwarded _ _ A _ _ I O) in T. rewrite high in T by lia.
 pose proof (well_bus _ I) as S0.
 destruct (wires _ I) as (D&_&_&_&_&_&_&_&XR).
 change StqWrite.cut with cut. rewrite T. change (158+3) with 161.
 rewrite (full _ _ _ 161 7 _ A S0 ltac:(lia) ltac:(lia) ltac:(lia) XR ltac:(rewrite U;exact (bitSlice_bounds 161 168 _))).
 exact U.
Qed.
Import CsrPathRowIssue StqFastTypeQBHeldOneIssue.
Definition dest st l:=StqWrite.cut (word st (GprIqLayout.arg l)) 158 7.
Theorem owner init env s j n k l :
 DutTrace.legal init env s j -> (n<128)%nat -> emission s j n k l ->
 (forall q,(k<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true) ->
 recorded_tag (fst(s j)) n=dest (fst(s k)) l.
Proof.
 intros L N [K [B [E [X [F D]]]]] U.
 pose proof (prefix _ _ _ _ k L (proj2 K)) as V.
 destruct (issued _ _ _ _ _ V (proj1 K) B E) as (t&m&[i [Z W]]&G&A&Y&R).
 pose proof (proj1 (proj1 Z)) as T.
 pose proof (prefix _ _ _ _ (S t) L ltac:(lia)) as Lt.
 destruct (Frame.at_edge _ _ _ _ Lt) as [d H].
 assert (P:WbRobEnqueue.targets (fst(s(S t))) n m) by exact (conj A (eq_trans (eq_sym Y) X)).
 destruct (WbRobEnqueue.selected _ _ _ _ H N P) as [M C].
 specialize (F t i Z). rewrite X,Nat2Z.id in F.
 pose proof (GprIqHistory.arrived _ _ _ _ _ _ _ V (fun q Q=>proj2 (proj2 (R q Q)))
   (GprIqGrant.select _ _ _ _ _ _ _ V G)) as J.
 unfold dest. rewrite (read _ _ _ _ _ _ l Lt (proj1 A) J).
 assert (RUN:forall q,(S t<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true).
 { intros q Q. destruct (Nat.lt_ge_cases q k);[exact (proj2 (proj2 (R q ltac:(lia))))|apply U;lia]. }
 assert (U0:unallocated s (S (S t)) j n).
 { intros q Q. destruct (Nat.lt_ge_cases q k);[apply F|apply D];lia. }
 assert (INIT:recorded_tag (fst(s(S(S t)))) n=WbRobOwned.rename s t m).
 { rewrite (WbRobOwner.at_alloc _ _ _ _ _ (prefix _ _ _ _ (S(S t)) L ltac:(lia)) N M),
     (RUN (S t) ltac:(lia)),C. reflexivity. }
 enough (Q:forall p,(S(S t)<=p<=j)%nat -> recorded_tag (fst(s p)) n=WbRobOwned.rename s t m)
   by (apply Q;lia).
 intros p. induction p as [|p IH];intro Q;[lia|].
 destruct (Nat.eq_dec (S p) (S(S t))) as [->|P0];[exact INIT|].
 rewrite (WbRobTag.capture _ _ _ _ _ (prefix _ _ _ _ (S p) L ltac:(lia)) N (U0 p ltac:(lia))).
 rewrite RUN by lia. apply IH;lia.
Qed.
End StqFastTypeQBHeldDest.
