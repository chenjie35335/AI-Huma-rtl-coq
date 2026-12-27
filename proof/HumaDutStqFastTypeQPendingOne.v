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
Module StqFastTypeQPendingOne.
Import StqUpdate SqNextWbPins StqFastTypeQPendingCheck StqFastTypeQPendingTools.
Local Opaque SqNextWbPins.ports route_list StqUpdate.all.
Lemma clear d st q :
 observed d st -> routed d st -> 0<=q<64 -> SqNextWb.notified st q=true ->
 (pending st q=false \/ SqNextWb.completed st q=true) -> word st (id (b5 (route q)))=0.
Proof.
 intros H R Q N V.
 destruct (checked _ Q) as (D0&D1&D2&D3&D4&D5&D6&D7&D8&D9&D10&D11&D12).
 destruct (cert _ Q) as (A&B&C&D&F&G&J&K&M&Y).
 pose proof (notified _ _ H q Q) as W. rewrite N in W.
 pose proof (invert d st H _ _ true D12 W) as X.
 pose proof (Stq.conjunction _ _ H _ _ _ _ _ D3 (flagbit _ _ H _ G) X) as G1.
 pose proof (Stq.conjunction _ _ H _ _ _ _ _ D7 (flagbit _ _ H _ J) X) as G2.
 pose proof (Stq.conjunction _ _ H _ _ _ _ _ D11 (flagbit _ _ H _ F) X) as G3.
 cbn [negb] in G1,G2,G3. rewrite andb_false_r in G1,G2,G3.
 pose proof (SqNextControl.sample d st H go 64 q ltac:(vm_compute;auto) Q ltac:(lia)) as S0.
 pose proof (invert d st H _ _ (SqNextWb.completed st q) D10 (proj2 S0)) as W0.
 pose proof (gate_and _ _ H _ _ _ _ _ (pending st q) _ D9 (SqNextWb.old _ _ H _ _ _ Y) W0) as P.
 assert (Z0:pending st q && negb (SqNextWb.completed st q)=false).
 { destruct V as [->| ->];[reflexivity|now rewrite andb_false_r]. }
 rewrite Z0 in P.
 pose proof (gate_or _ _ H _ _ _ _ _ _ _ D8 P G3) as U.
 pose proof (disabled _ _ H _ _ _ D6 G2 U) as V2.
 pose proof (guarded _ _ H _ _ _ _ _ _ R B D M D4 D5 V2 U) as X2.
 pose proof (disabled _ _ H _ _ _ D2 G1 X2) as V1.
 pose proof (guarded _ _ H _ _ _ _ _ _ R A C K D0 D1 V1 X2) as X1.
 exact (Stq.result _ _ H _ _ _ _ D0 X1).
Qed.
Lemma next start env s j q :
 DutTrace.legal start env s (S j) -> 0<=q<64 ->
 let st:=fst (s j) in let after:=fst (s (S j)) in
 pending after q= (SqNextWb.live st q && flag st (id (b5 (route q)))).
Proof.
 intros L Q st after. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 destruct (SqNextWbPins.valid _ Q) as (_&E&_&_&_&_&T&_).
 destruct (cert _ Q) as (_&_&_&_&_&_&_&_&_&D).
 refine (SqNextWb.update _ _ H _ _ 24 5 _ U Q ltac:(lia) T D
    (SqNextWb.packed_value _ _ _ _ q (DutEdge.previous _ _ _ _ L) Q) _).
 unfold SqNextWb.assembled,SqNextWb.packed. fold st. destruct (SqNextWb.live st q);[|reflexivity].
 repeat (rewrite cut_split by lia;
      cbv [Z.ltb Z.compare Pos.compare Pos.compare_cont Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double]).
 rewrite cut_zero by lia. unfold flag. destruct (full _ _ H _ 1 ltac:(lia) E) as [X _].
 fold st in X. set (z:=word st (id (b5 (route q)))) in *. change (0<=z<2) in X.
 assert (z=0 \/ z=1) as [->| ->] by lia;reflexivity.
Qed.
End StqFastTypeQPendingOne.
