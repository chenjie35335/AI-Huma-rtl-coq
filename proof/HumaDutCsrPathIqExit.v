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
From Huma Require Import HumaDutGprOpFlow HumaDutGprOpRaw HumaDutGprOpPins HumaDutGprLastImmRaw HumaDutGprLastImmPins
 HumaDutGprLastNormal HumaDutStqFastTypeTree HumaDutStqFastTypePins HumaDutStqFastTypeEval HumaDutStqFastTypeGate HumaDutExAlu.

From Huma Require Import HumaDutLoadHistory HumaDutStqFastTypeFlow HumaDutPc HumaDutCsrPathId HumaDutCsrPathFlow HumaDutCsrPathRaw HumaDutCsrPathField HumaDutCsrNormalImmediate HumaDutNpcDeepFormats HumaDutNpcDeepDecode HumaDutNpcDeepPins.

From Huma Require Import HumaDutGprIqHistory HumaDutCsrPathDecoded HumaDutRobDoneDispatch HumaDutGprOpIqTree
 HumaDutGprOpIqPacket HumaDutGprOpIqRoute HumaDutCsrPathIqFf HumaDutCsrPathIq.
From Huma Require Import HumaDutCsrPathDispatch HumaDutCsrPathLink HumaDutCsrNormalSlotFields HumaDutCsrNormalIssue.

From Huma Require Import HumaDutMatchRead HumaDutCsrPathRename HumaDutGprLastOp HumaDutSqNextReplay HumaDutStqFastTypeLink
 HumaDutGprIqGrant HumaDutCsrPathRequest HumaDutCsrPathWindow HumaDutCsrNormalSlotMux HumaDutCsrNormalSlotHistory HumaDutCsrPathCommit.
From Huma Require Import HumaDutCsrPathAllocation HumaDutCsrPathClassFlow.
From Huma Require Import HumaDutCsrPathElim HumaDutWbRobGroup HumaDutGprIqDispatch HumaDutGprIqLayout.
From Huma Require Import HumaDutCsrPathRowIssue HumaDutCsrPathRowLaunch HumaDutCsrPathClassHistory HumaDutCsrNormalSlotGate.
From Huma Require Import HumaDutCsrPathMux HumaDutGprOpSelect HumaDutGprOpSource HumaDutExAluGpr HumaDutCsrPathRowHistory.
From Huma Require Import HumaDutNpcDeepLifeWindow HumaDutNpcDeepLifeWait
 HumaDutRobDoneRecovery HumaDutRobDoneProgress HumaDutRobDoneStep HumaDutRobDoneOccupancy HumaDutRobDoneSpan
 HumaDutRobDoneCapacity HumaDutRobDoneRetention HumaDutSqNextFields HumaDutSqNextEntries HumaDutCsrPathHead HumaDutWbRobOrigin.
From Huma Require Import HumaDutCsrPathResident HumaDutCsrPathSerialFirst HumaDutCsrPathSerialType
 HumaDutCsrPathRowCsr HumaDutCsrPathClassHistory.
From Huma Require Import HumaDutCsrPathSerialOwner HumaDutCsrNormalBuffer HumaDutCsrNormalHistory.
From Huma Require Import HumaDutCsrPathSerialLive HumaDutSpecCommit HumaDutStateNextCondition.
From Huma Require Import HumaDutCsrPathCompletion HumaDutNpcDeepTagOrder HumaDutStqFastTypeQRing HumaDutStqFastTypeQRAge
 HumaDutStqFastTypeQBOrder HumaDutStqFastTypeQBBirth HumaDutStqFastTypeQBLaneOrder
 HumaDutCsrPathIqVersionWriter HumaDutStqFastTypeQBDSample HumaDutStqFastTypeQBOrigin.
From Huma Require Import HumaDutStqFastTypeQBPaidResident HumaDutStqFastTypeQBPaidWindow HumaDutStqFastTypeQBKeep HumaDutStqFastTypeQRShift HumaDutStqFastTypeQRRepair HumaDutStqFastTypeQOwned HumaDutStqFastTypeQRAge HumaDutNpcDeepLifeWait HumaDutNpcDeepLifeWindow HumaDutRobDoneOffers HumaDutStqFastTypeQRing HumaDutStqFastTypeQBBirth.
From Huma Require Import HumaDutStqFastTypeQBSingleExit HumaDutWbRobEnqueue.
Module CsrPathIqExit.
Import NpcDeepLifeWindow WbRobRetained. 
Definition retired env (s:nat->IFF) q n a k :=
 exists h,EdgeRetire.rob_valid (fst(s q)) h=1 /\ RobPhysical.index (fst(s q)) h=n /\
 flag (fst(s q)) 89879=false /\ StqFastTypeQBBirth.branch env s q n a k.
Lemma path start env s a u k n :
 DutTrace.legal start env s u -> (a<u)%nat -> (n<128)%nat -> WbRobEnqueue.targets (fst(s a)) n k ->
 (forall q,(a<=q<u)%nat -> running env s q) ->
 (forall q,(a<q<u)%nat -> RobHistory.continuous env s a q n -> NpcDeepLifeWait.survives (fst(s q)) n) ->
 (exists q,(a<q<u)%nat /\ retired env s q n a k) \/ RobHistory.continuous env s a u n.
Proof.
 induction u as [|u IH];intros L A N T R G;[lia|].
 pose proof (DutEdge.previous _ _ _ _ L) as O. destruct (Frame.at_edge _ _ _ _ O) as [d H].
 pose proof (R u ltac:(lia)) as B. pose proof (NpcDeepLifeWait.power _ _ _ _ O (proj1 B)) as V.
 destruct (Nat.eq_dec a u) as [->|E].
 - right. split;[lia|]. split.
   + intros x X. replace x with u by lia. split;[exact V|]. split;[exact (proj2 B)|].
     split;[exact N|]. exact (inserted _ _ _ _ _ L B N (proj1 (WbRobEnqueue.selected _ _ _ _ H N T))).
   + intros x X;lia.
 - destruct (IH O ltac:(lia) N T ltac:(intros;apply R;lia) ltac:(intros q Q;apply G;lia)) as [(q&Q&U)|C].
   { left. exists q. split;[lia|exact U]. }
   pose proof (G u ltac:(lia) C) as S0.
   assert (Y:retired env s u n a k \/ holds (fst(s u)) n).
   { destruct (flag (fst(s u)) 57664) eqn:F.
     { right. intros x X D. rewrite F. exact (S0 F x X D). }
     destruct (Z_lt_ge_dec (0) (RobOccupancy.used (fst(s u)))) as [U|U].
     2:{ right. intros x X D. rewrite F;lia. }
     destruct (proj2 (proj2 (proj2 (proj1 (proj2 C) (u-1)%nat ltac:(lia))))) as [x [X D]].
     replace (S (u-1)) with u in X,D by lia.
     destruct (Z_lt_ge_dec x (RobOccupancy.used (fst(s u)))) as [J|J].
     + left. exists (Z.to_nat x). split.
       * 
         apply (proj2 (proj2 (RobSpan.spec d _ H) _)). unfold RobOccupancy.used in J. lia.
       * split;[apply Nat2Z.inj;rewrite RobProgress.index,Z2Nat.id by lia;exact D|].
         exact (conj (proj2 B) (conj C T)).
     + right. intros y W Y. rewrite F.
       pose proof (proj1 (proj2 (next _ _ _ _ L B))) as Z.
       unfold RobProgress.address in D,Y. unfold RobCapacity.bounded in Z.
       pose proof (Z.div_mod (RobCursor.head (fst(s u))+x) 128 ltac:(lia)).
       pose proof (Z.div_mod (RobCursor.head (fst(s u))+y) 128 ltac:(lia)). lia. }
   destruct Y as [Y|Y];[left;exists u;split;[lia|exact Y]|right].
   pose proof (proj2 (proj2 (proj2 (proj1 (proj2 C) (u-1)%nat ltac:(lia))))) as Live.
   replace (S (u-1)) with u in Live by lia.
   exact (RobHistory.extend _ _ _ _ _ C V (proj2 B)
      (conj N (advance _ _ _ _ _ L B Live Y)) (occupied _ _ _ _ _ L ltac:(lia) Live N)).
Qed.
End CsrPathIqExit.
