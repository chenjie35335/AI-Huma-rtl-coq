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
Module CsrPathRowIssue.
Import MatchExtract MatchTree GprIqLayout WbRobRetained GprIqHistory CsrPathRowLaunch CsrPathRowHistory.
Definition tag st l:=cut (word st (arg l)) 19 7.
Definition entry (s:nat->IFF) t k l i :=
 bound s t k i /\ GprIqStage.active (fst(s(S t))) i=true /\ pick (fst(s k)) 1 (take l i)=1.
Definition route (s:nat->IFF) t m k l :=
 exists i, entry s t k l i /\ GprIqDispatch.placed (fst(s(S t))) m i.
Theorem issued init env s k l :
 DutTrace.legal init env s k -> (0<k)%nat -> (l<6)%nat -> flag (fst(s k)) (emit l)=true ->
 exists t m, route s t m k l /\ GprIqGrant.route s t m k (arg l) /\
  RobEnqueue.active (fst(s(S t))) m /\
  tag (fst(s k)) l=RobDispatch.index (fst(s(S t))) m /\
  (forall q,(S t<=q<k)%nat -> running env s q).
Proof.
 intros L K J E.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (CsrPathRowLaunch.selected _ _ _ H J E) as (i&I&A).
 pose proof (CsrPathRowRead.current _ _ _ _ H J I A) as Y.
 destruct (history _ _ _ _ _ L K I Y) as (t&B&F&R).
 pose proof (proj1 B) as T.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [e U].
 destruct (CsrPathRowDispatch.allocation _ _ _ U I F) as (p&P&W&V).
 destruct (CsrPathRowDispatch.recover _ _ _ U P V) as (m&M&O&G).
 assert (D:GprIqGrant.route s t m k (arg l)).
 { exists i,p,l. exact (conj B (conj J (conj eq_refl (conj O (conj W A))))). }
 exists t,m. split.
 - exists i. split;[exact (conj B (conj F A))|]. unfold GprIqDispatch.placed. now rewrite <- G.
 - split;[exact D|]. split;[exact M|]. split;[|exact R].
   destruct (CsrPathIq.traced _ _ _ _ _ _ _ L (fun q Q=>proj2 (proj2 (R q Q)))
      (GprIqGrant.select _ _ _ _ _ _ _ L D)) as (z&Own&C).
   pose proof (proj1 M) as X. rewrite (GprOpIqRoute.forwarded _ _ U _ _ X Own) in C.
   specialize (C CsrPathIqFf.Rob). cbn [CsrPathIqFf.start CsrPathIqFf.width] in C.
   rewrite GprOpIqPacket.low in C by lia.
   destruct (CsrPathDispatch.certify _ X) as (_&_&_&_&_&_&_&_&Pin&_).
   rewrite (extract _ _ 19 7 _ _ (GprOpIqTree.well_bus _ X) ltac:(lia) ltac:(lia)
    ltac:(rewrite (proj1 (GprOpIqTree.wires _ X));lia) Pin) in C.
   unfold cut in C. rewrite StqWrite.cut_zero in C by lia. exact C.
Qed.
Definition fresh (s:nat->IFF) k l :=
 let n:=Z.to_nat (tag (fst(s k)) l) in
 forall t i, entry s t k l i -> unallocated s (S(S t)) k n.
Theorem identify init env s j k n l :
 DutTrace.legal init env s j -> (0<k<=j)%nat -> (n<128)%nat -> (l<6)%nat ->
 flag (fst(s k)) (emit l)=true -> tag (fst(s k)) l=Z.of_nat n ->
 fresh s k l -> unallocated s k j n ->
 exists t m, WbRobNonzero.allocated_lane s j n t m /\ route s t m k l.
Proof.
 intros L K N J E X R U.
 destruct (issued _ _ _ _ _ (prefix _ _ _ _ k L (proj2 K)) (proj1 K) J E)
  as (t&m&[i [Z W]]&_&A&Y&_).
 pose proof (proj1 (proj1 Z)) as T.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [d H].
 assert (V:WbRobEnqueue.targets (fst(s(S t))) n m) by exact (conj A (eq_trans (eq_sym Y) X)).
 destruct (WbRobEnqueue.selected _ _ _ _ H N V) as [B C].
 exists t,m. split;[|exists i;exact (conj Z W)].
 split;[|exact V]. split;[lia|]. split;[exact B|].
 specialize (R t i Z). rewrite X,Nat2Z.id in R.
 intros p Q. destruct (Nat.lt_ge_cases p k);[apply R|apply U];lia.
Qed.
End CsrPathRowIssue.
