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
From Huma Require Import HumaDutStqFastTypeQBLayout HumaDutExLoadBits HumaDutRobFlags.
Module StqFastTypeQBClear.
Import StqUpdate StqFastTypeQBLayout.
Local Opaque pins all.
Definition tag st q:=word st (StqArray.base q).
Definition lower st q:=word st (id (g q)).
Definition cleared st k:=Z.testbit (word st 236992) k.
Lemma member_driven p w e : drives p w e -> member (row_at cells) p w.
Proof. unfold drives,member. intro A. rewrite A. split;reflexivity. Qed.
Lemma alive st q : 0<=q<64 -> (pick st 1 (live q)=?1)=MemReadyStore.live st q.
Proof.
 intro Q. unfold MemReadyStore.live.
 replace (Z.shiftr (pick st 64 MemReadyStore.vec mod 2^64) q mod 2^1)
   with (bitSlice (pick st 64 MemReadyStore.vec mod 2^64) q (q+1)).
 2:{ rewrite bitSlice_alt by lia. unfold bitSlice'. replace (q+1-q) with 1 by lia.
     rewrite Z.shiftr_div_pow2 by lia. reflexivity. }
 rewrite Reclaim.extract,Z.mod_pow2_bits_low by lia.
 assert (Y:pick st 64 MemReadyStore.vec=bitSlice (word st 117591) 0 64) by reflexivity.
 rewrite Y. unfold bitSlice at 1. rewrite Z.land_spec,Z.shiftr_spec by lia.
 change ((pick st 1 (live q)=?1)=Z.testbit (word st 117591) (q+0) && Z.testbit (Z.ones 64) q).
 rewrite Z.ones_spec_low,andb_true_r,Z.add_0_r by lia.
 rewrite <- Reclaim.extract by lia. reflexivity.
Qed.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma inverted k : 0<=k<32 -> Z.testbit (word st 157134) k=negb (cleared st k).
Proof.
 intro I.
 pose proof (PhysicalPc.get d st H 236992 32 849 1020 ltac:(vm_compute;auto)) as A.
 exact (ExLoadBits.drive d st H (ReadZero.L 157134 5 885) 32
  (ExLoadBits.invert (RV.resize 32 (node 236992))) _ ltac:(lia) ltac:(vm_compute;reflexivity)
   (ExLoadBits.inverted _ _ _ _ _ (ExLoadBits.sized d st 32 _ _ ltac:(lia)
       (ExLoadBits.from_good d st 32 (node 236992) _ A))) k I).
Qed.
Variable q:Z.
Hypothesis Q:0<=q<64.
Lemma active : word st (id (y q))=if MemReadyStore.live st q then word st (id (m q)) else tag st q.
Proof.
 destruct (check q Q) as (B&R&_&_&_&M&Y&_).
 pose proof (RobFlags.bit_at d st H (live q)
   ltac:(split;[vm_compute;auto|cbn [live offset size];lia])) as L.
 rewrite (alive _ _ Q) in L. unfold tag. rewrite <- B.
 destruct (full d st H _ 32 ltac:(lia) (member_driven _ _ _ M)) as [P A].
 destruct (full d st H _ 32 ltac:(lia) R) as [T D].
 apply (Stq.result d st H _ _ _ _ Y). apply (compute d st H _ _ _ _ _ _ Y).
 apply Pack.resize_same;[lia|destruct (MemReadyStore.live st q);assumption|].
 unfold ev. cbn [evalExpr]. unfold ev in L,A,D. rewrite L,A,D. destruct (MemReadyStore.live st q);reflexivity.
Qed.
Lemma masked k : 0<=k<32 -> Z.testbit (word st (id (m q))) k=Z.testbit (tag st q) k && negb (cleared st k).
Proof.
 intro I. destruct (check q Q) as (B&R&_&_&_&M&_).
 unfold tag. rewrite <-B,<-inverted by lia.
 exact (ExLoadBits.drive d st H (ReadZero.L (id (m q)) (pg (m q)) (ix (m q))) 32
   (VExprBinOp VBinBAnd (ref (old q 0)) (node 157134)) _ ltac:(lia) M
   (ExLoadBits.conjunction d st 32 _ _ _ _
      (ExLoadBits.from_good _ _ _ _ _ (full d st H _ 32 ltac:(lia) R))
      (ExLoadBits.from_good d st 32 (node 157134) _ (PhysicalPc.get d st H 157134 32 5 885 ltac:(vm_compute;auto)))) k I).
Qed.
Lemma held : routed d st -> SqNextControl.fresh st q=false -> lower st q=word st (id (y q)).
Proof.
 intros U F. destruct (check q Q) as (_&_&_&_&P&_&Y&G&_).
 destruct (U _ _ _ P) as [u0 X]. destruct (StqUpdate.valid _ Q) as [V _].
 pose proof (flagbit d st H _ V) as L. unfold SqNextControl.fresh in F. rewrite F in L.
 destruct (full d st H _ 32 ltac:(lia) (member_driven _ _ _ Y)) as [W Z0].
 apply (Stq.result d st H _ _ _ _ G). apply (compute d st H _ _ _ _ _ _ G).
 apply Pack.resize_same;[lia|exact W|].
 unfold ev,ref,node,a. cbn [evalExpr]. unfold rd in X. unfold PhysicalGuard.read in L. unfold ev,ref,node in Z0. cbn [evalExpr] in Z0. rewrite L,X,Z0. reflexivity.
Qed.
End Logic.
End StqFastTypeQBClear.
