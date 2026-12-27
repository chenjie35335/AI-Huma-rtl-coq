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
From Huma Require Import HumaDutStq HumaDutStqUpdate HumaDutStqWrite HumaDutRobDoneTally
 HumaDutNpcDeepPickCount HumaDutNpcDeepPickCompare HumaDutNpcDeepPickSelect HumaDutNpcDeepIqRoute HumaDutRobDoneOffers.
From Huma Require Import HumaDutNpcDeepBackLeast HumaDutNpcDeepPickOneHot HumaDutNpcDeepIqHistory HumaDutNpcDeepIqLayout HumaDutRobDoneExecute.
From Huma Require Import HumaDutNpcDeepBackGrant HumaDutNpcDeepIqStage.
From Huma Require Import HumaDutNpcDeepBackReady HumaDutNpcDeepBackFf HumaDutNpcDeepBackRead HumaDutMatchPipeEdge HumaDutRobDoneHead HumaDutNpcDeepLaunch HumaDutNpcNextOrigin.
From Huma Require Import HumaDutNpcDeepPickOrder HumaDutNpcDeepPickExclusive HumaDutNpcDeepIqActive HumaDutNpcDeepPickSelect HumaDutNpcDeepPickRequest HumaDutRobDoneSend.
From Huma Require Import HumaDutNpcDeepBackActive HumaDutNpcDeepPickAssignment.
From Huma Require Import HumaDutNpcDeepBackId HumaDutNpcDeepBackKeep HumaDutNpcDeepBackHistory HumaDutNpcDeepBackDispatch HumaDutNpcDeepIqRead HumaDutNpcDeepIqWrite HumaDutNpcDeepIqTree HumaDutGprOpIqPacket HumaDutRobDoneDispatch HumaDutRobDoneIssueData.
From Huma Require Import HumaDutNpcDeepPickOneHot HumaDutGprIqMask HumaDutMatchFtqLogic.
From Huma Require Import HumaDutNpcDeepTagFf HumaDutStqFastTypeQBClear HumaDutStqFastTypeQBDispatch HumaDutStqFastTypeQBOr HumaDutStqFastTypeQBMatrix HumaDutStqFastTypeQBTrace HumaDutExLoadBits.
From Huma Require Import HumaDutNpcDeepTagStep HumaDutStqFastTypeQBTagReplay HumaDutStqFastTypeQBTagPort HumaDutNpcDeepEpochUnique HumaDutNpcDeepLifeGiven HumaDutNpcDeepPickCapacity HumaDutWbRobEnqueue.
From Huma Require Import HumaDutNpcDeepTagPort HumaDutNpcDeepLifeRow.
From Huma Require Import HumaDutNpcDeepTagBits HumaDutNpcDeepRelay HumaDutRobDoneIssue HumaDutRobDoneExecute HumaDutInput HumaDutRetire.
From Huma Require Import HumaDutNpcDeepTagRelay HumaDutNpcDeepTagHeld HumaDutNpcDeepJointLaunch HumaDutNpcDeepJointAlive HumaDutNpcDeepJointAll HumaDutNpcDeepJointBlock HumaDutNpcDeepJointWait HumaDutNpcDeepJointRedirect HumaDutNpcDeepEpochEarlier HumaDutNpcDeepLifeWait HumaDutNpcDeepLifeWindow HumaDutNpcDeepPickUnique HumaDutNpcDeepBackTag HumaDutRobDoneHistory HumaDutRobDoneRecovery HumaDutRobDoneLaunch HumaDutRobDoneRedirect HumaDutRobDonePacket HumaDutRobDoneWinner HumaDutRobDonePhysical HumaDutWbRobEdge HumaDutRobDoneProgress HumaDutStqFastTypeQBBirth HumaDutStqFastTypeQRProof HumaDutStqFastTypeQPlain HumaDutStqFastTypeQRRepair HumaDutStqFastTypeQBGrantAt.
From Huma Require Import HumaDutNpcDeepTagClaim HumaDutArbBus HumaDutRobDoneCursor HumaDutRobDoneHead.
From Huma Require Import HumaDutNpcDeepTagWinner.
From Huma Require Import HumaDutNpcDeepTagEdge.

From Huma Require Import HumaDutNpcDeepJalRecWinner HumaDutNpcDeepJalRecRelay HumaDutNpcDeepJalPath
 HumaDutNpcDeepIqPull HumaDutNpcDeepLifeAllocate HumaDutNpcDeepLifeRow HumaDutNpcDeepBackRead
 HumaDutNpcDeepInverse HumaDutNpcDeepPickAssignment HumaDutNpcDeepPickCapacity HumaDutNpcDeepPickCount
 HumaDutNpcDeepPickOrder HumaDutNpcDeepPickRequest HumaDutNpcDeepPickOneHot HumaDutNpcDeepPickCompare
 HumaDutNpcDeepEpochUnique HumaDutNpcDeepFlow HumaDutStqFastTypeQBPositive HumaDutStqFastTypeLink
 HumaDutNpcDeepPorts HumaDutNpcDeepIndex HumaDutNpcDeepIqHistory HumaDutMatchExtract.

From Huma Require Import HumaDutNpcDeepJalRecPath.

From Huma Require Import HumaDutNpcDeepJalRecRoute HumaDutNpcDeepJalIbSelected HumaDutNpcDeepJalIbEntry
 HumaDutNpcDeepJalIbOrigin HumaDutNpcDeepJalIbQueue HumaDutNpcDeepJalIbUnique HumaDutNpcDeepJalIbAgeOrigin
 HumaDutNpcDeepJalIbAgeCapacity HumaDutNpcDeepJalIbAgeCover HumaDutNpcDeepJalIbAgeDistance
 HumaDutNpcDeepBundle HumaDutNpcDeepVector HumaDutMatchDecodeBus HumaDutMatchReplay HumaDutMatchPipeEdge
 HumaDutMatchLatch HumaDutMatchFront HumaDutStqFastTypeQBOrigin HumaDutWbRobGeneration HumaDutNpcDeepJalIqOrigin.
Import MatchFront NpcDeepJalIqOrigin MatchPipeEdge NpcDeepJalIbAgeCapacity.

From Huma Require Import HumaDutNpcDeepJointNext HumaDutNpcDeepJalRecFetch HumaDutNpcDeepJalRecOrder
 HumaDutPipelineOrderRob HumaDutNpcDeepJalIbAgeGeneration HumaDutNpcDeepJalIbAgeLive HumaDutNpcDeepJalIbAgeTail
 HumaDutNpcDeepJalIbAgeNext HumaDutNpcDeepJalIbAgeLedger HumaDutNpcDeepJalIbAgeGate HumaDutNpcDeepJalIbAgeSpace
 HumaDutStqFastTypeQREdge HumaDutStqFastTypeQBSpan HumaDutFrontTail HumaDutNpcDeepLifeWindow.

From Huma Require Import HumaDutNpcDeepJalRecSource.
Import NpcDeepJalRecSource NpcDeepJalIbAgeLedger NpcDeepJalIbAgeTail NpcDeepJalIbAgeSpace.

From Huma Require Import HumaDutNpcDeepJalRecInterval.
Import NpcDeepJalRecInterval.
Module NpcDeepJalRecCount.
Definition exact_tail s h j:=ftq (cycle s j)=(ftq (cycle s h)+groups s h j) mod 64.
Lemma zero s h:groups s h h=0.
Proof. unfold groups,age;lia. Qed.
Lemma combine s h g j:groups s h j=groups s h g+groups s g j.
Proof. unfold groups,age;lia. Qed.
Lemma restore s g j:exact_tail s g j -> 0<groups s g j ->
 word (cycle s j) 236993=ftq (cycle s g) ->
 discard (cycle s j)<groups s g j.
Proof.
 unfold exact_tail,discard. intros T G A. rewrite T,A,Zminus_mod_idemp_l,Zminus_mod_idemp_r by lia.
 replace (ftq (cycle s g)+groups s g j-(ftq (cycle s g)+1)) with (groups s g j-1) by lia.
 pose proof (Z.mod_le (groups s g j-1) 64 ltac:(lia) ltac:(lia)). lia.
Qed.
Theorem positive init env s j:DutTrace.legal init env s j -> protocol env s j ->
 forall h,interval env s h j -> forall v,(h<v<=j)%nat ->
 0<groups s h v /\ exact_tail s h v.
Proof.
 induction j as [|j IH];intros L C h [B [A X]] v V;[lia|].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 specialize (IH P (NpcDeepJalRecSource.prefix env s (S j) j ltac:(lia) C)).
 assert (Y:forall u,(h<u<=j)%nat -> 0<groups s h u /\ exact_tail s h u).
 { intros u U. apply IH;[split;[lia|split;[exact A|intros;apply X;lia]]|exact U]. }
 destruct (Nat.eq_dec v (S j)) as [->|N];[|apply Y;lia].
 destruct (X j ltac:(lia)) as [[W F] R].
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 assert (Q:0<=groups s h j /\ exact_tail s h j).
 { destruct (Nat.eq_dec h j) as [->|N].
   - unfold exact_tail. rewrite zero,Z.add_0_r. split;[lia|].
     symmetry. apply Z.mod_small. exact (proj1 (PhysicalPc.get d (cycle s j) H 255825 6 862 1093 ltac:(vm_compute;auto))).
   - destruct (Y j ltac:(lia));split;[lia|assumption]. }
 destruct Q as [Z T]. unfold exact_tail in *.
 pose proof (FrontTail.update _ _ _ _ L) as E. rewrite W in E. unfold FrontTail.next in E. rewrite F in E.
 change (ftq (cycle s (S j))=if flag (cycle s j) 236994 then (word (cycle s j) 236993+1) mod 64
     else (ftq (cycle s j)+alloc (cycle s j)) mod 64) in E.
 rewrite E,groups_tick. unfold lost.
 pose proof (range (cycle s j)) as U.
 destruct (flag (cycle s j) 236994) eqn:M.
 - destruct (R eq_refl) as (g&G&S0&D).
   pose proof (covered _ _ _ _ _ P (NpcDeepJalRecSource.prefix env s (S j) j ltac:(lia) C) S0) as K.
   destruct (IH g K j (conj (proj1 K) (Nat.le_refl j))) as [D0 D1].
   pose proof (restore _ _ _ D1 D0 D) as J.
   assert (N:0<=groups s h g).
   { destruct (Nat.eq_dec h g) as [->|N];[rewrite zero;lia|].
     pose proof (proj1 K). pose proof (proj1 (Y g ltac:(lia)));lia. }
   assert (A0:alloc (cycle s j)=0).
   { destruct (Z.eq_dec (alloc (cycle s j)) 1) as [P0|P0];[|lia].
     pose proof (proj2 (NpcDeepJalIbAgeGate.granted d (cycle s j) H P0));congruence. }
   rewrite A0,Z.add_0_r. split.
   + pose proof (combine s h g j). lia.
   + exact (back _ _ _ T).
 - rewrite Z.sub_0_r. split.
   + destruct (Nat.eq_dec h j) as [->|N];[lia|pose proof (proj1 (Y j ltac:(lia)));lia].
   + rewrite T,Z.add_mod_idemp_l,Z.add_assoc by lia. reflexivity.
Qed.
End NpcDeepJalRecCount.
