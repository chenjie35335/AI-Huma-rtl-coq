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
Module StqFastTypeQCutAgree.
Import StqFastTypeQCredit StqFastTypeQStep StqFastTypeQRInventory StqFastTypeQRing RobOccupancy
 StqFastTypeQClamp StqFastTypeQFree StqFastTypeQIdentity StqFastTypeQRWindow StqFastTypeQCutMux
 StqFastTypeQRRepair.
(* Only live slots matter. No obligation is placed on stale masks behind the tail,
   or on uncommitted entries when the same edge flushes the ROB. *)
Definition mask st :=
 flag st 236994=true -> forall p,0<=p<64 -> MemReadyStore.live st p=true ->
 if delta st p <? SqCursor.committed st then hit st p=false
 else flag st 89879=false ->
 hit st p=(RobRecover.offset st <? (stored st p-RobCursor.head st) mod 128).
Definition avail st:=if flag st 89879 then SqCursor.committed st else MemReadyRing.count st.
Definition keep st:=SqCursor.committed st+prefix st (retained st).
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Hypothesis V:RobCapacity.valid st.
Hypothesis D:flag st 89879=false -> RobRecover.in_window st.
Hypothesis T:total st.
Hypothesis O:StqFastTypeQCutMap.ordered st.
Hypothesis F:flag st 236994=true.
Hypothesis M:mask st.
Lemma bounds : 0<=keep st<=avail st /\ avail st<=64.
Proof.
 unfold keep,avail,retained.
 pose proof (proj1 (PhysicalPc.get d st H 247221 7 856 711 ltac:(vm_compute;auto))) as B.
 fold (SqCursor.committed st) in B.
 pose proof (StqFastTypeQRReset.room _ T) as U. destruct T as [T1 T2].
 destruct (flag st 89879) eqn:E;[rewrite zero;lia|].
 pose proof (proj1 (RobRecover.offset_value d st H)).
 specialize (D eq_refl). unfold RobRecover.in_window in D.
 pose proof (StqFastTypeQRKeep.monotone st 0 (RobRecover.offset st+1) ltac:(lia)). rewrite zero in H1.
 pose proof (StqFastTypeQRKeep.monotone st (RobRecover.offset st+1) (Done.count st) ltac:(lia)). lia.
Qed.
Lemma slot k : 0<=k<avail st -> Z.testbit (word st 117450) k=(keep st<=?k).
Proof.
 intro K. pose proof bounds as B. rewrite (corresponds d st k H F ltac:(lia)).
 set (p:=position st k).
 assert (Q:0<=p<64) by (apply Z.mod_pos_bound;lia).
 assert (X:delta st p=k).
 { unfold delta,p,position. rewrite Zminus_mod_idemp_l,Z.add_simpl_r,Z.mod_small by lia. reflexivity. }
 assert (A:k<MemReadyRing.count st).
 { destruct T as [T1 T2]. unfold avail in K. destruct (flag st 89879);[|lia].
   pose proof (StqFastTypeQRKeep.monotone st 0 (Done.count st) ltac:(unfold RobCapacity.valid in V;lia)).
   rewrite zero in H0. lia. }
 pose proof (M F p Q (proj2 (live d st p H Q) ltac:(lia))) as Y. rewrite X in Y.
 destruct (k <? SqCursor.committed st) eqn:E.
 - apply Z.ltb_lt in E. rewrite Y. symmetry. apply Z.leb_gt. unfold keep.
   pose proof (proj1 (RobTally.range (fun i=>store st (Z.of_nat i)) (Z.to_nat (retained st)))).
   unfold prefix. lia.
 - apply Z.ltb_ge in E. assert (U:flag st 89879=false) by (unfold avail in K;destruct (flag st 89879);[lia|reflexivity]).
   destruct (O p Q ltac:(lia)) as [x [I [S [W C]]]].
   rewrite (Y U),W. unfold RobProgress.address. rewrite Zminus_mod_idemp_l,Z.add_simpl_l,Z.mod_small by
     (unfold RobCapacity.valid in V;lia).
   unfold keep,retained. rewrite U. apply Bool.eq_true_iff_eq. rewrite Z.ltb_lt,Z.leb_le.
   split.
   + intro L. pose proof (proj1 (RobRecover.offset_value d st H)).
     pose proof (StqFastTypeQRKeep.monotone st (RobRecover.offset st+1) x ltac:(lia)). lia.
   + intro L. destruct (Z_lt_ge_dec (RobRecover.offset st) x);[lia|].
     pose proof (StqFastTypeQRKeep.monotone st (x+1) (RobRecover.offset st+1) ltac:(lia)) as Z0.
     rewrite grow,S in Z0 by lia. change (Z.b2z true) with 1 in Z0. lia.
Qed.
Lemma clamped : gain st=0 -> kept st=keep st.
Proof.
 intro X. destruct bounds as [B W].
 assert (P:good d st 7 (node 117306) (avail st)).
 { unfold avail. destruct (flag st 89879) eqn:U.
   - assert (Y:gain st<=prefix st (Done.count st)).
     { rewrite X,<- (zero st). apply StqFastTypeQRKeep.monotone. unfold RobCapacity.valid in V;lia. }
     pose proof (StqFastTypeQRFlush.flushed d st H T U Y) as A.
     unfold credit in A. rewrite X,Z.add_0_r,Z.min_r in A by exact (StqFastTypeQRReset.room _ T). exact A.
   - pose proof (unflushed d st H (proj1 T) U) as A. unfold amount in A. rewrite (quiet d st H F),Z.add_0_r in A. exact A. }
 apply (StqFastTypeQCutClamp.cut d st _ _ H P F B W).
 - intros k K. rewrite slot by lia. apply Z.leb_gt;lia.
 - intro K. rewrite slot by lia. apply Z.leb_refl.
Qed.
End Logic.
End StqFastTypeQCutAgree.
