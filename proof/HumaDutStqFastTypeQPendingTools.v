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
From Huma Require Import HumaDutStqFastTypeQLink HumaDutNpcNextGates HumaDutNpcNextExpect
 HumaDutNpcNextCarry HumaDutNpcNextTable HumaDutNpcNextPort HumaDutWbRobCommit HumaDutSqNextWb
 HumaDutSqNextFields HumaDutSqNextEntries HumaDutStqFastTypeQEdge HumaDutRobDoneProgress.
From Huma Require Import HumaDutStqFastTypeQGrant HumaDutStqFastTypeQCursor HumaDutStqFastTypeQRank
 HumaDutStqFastTypeQSend HumaDutStqCommit HumaDutNpc HumaDutLdEnable HumaDutSqNextGeneration.
From Huma Require Import HumaDutStqFastTypeQOpEdge HumaDutStqFastTypeQOpLink.
From Huma Require Import HumaDutLdOwnerClass HumaDutRobDoneOffers.

From Huma Require Import HumaDutStqFastTypeQFree HumaDutMemReadyStore HumaDutMemReadyRing.


From Huma Require Import HumaDutStqArray.
From Huma Require Import HumaDutStqFastTypeQIdLayout.
From Huma Require Import HumaDutStqFastTypeQIdentity HumaDutStqFastTypeQPins.
From Huma Require Import HumaDutStqFastTypeQIdCert HumaDutStqFastTypeQHit HumaDutStqFastTypeQReverse.
From Huma Require Import HumaDutStqFastTypeQOwners HumaDutRobDoneDispatch.
From Huma Require Import HumaDutStqFastTypeQRoom HumaDutRobDoneSend.
From Huma Require Import HumaDutStqFastTypeQIdMatrix.
From Huma Require HumaStoreChecker.

From Huma Require Import HumaDutSqNextWbPins HumaDutStqArray HumaDutStqRead HumaDutSqWbd HumaDutReadTree.
Module StqFastTypeQPendingTools.
Import StqUpdate SqNextWbPins.
Definition pending st q:=StqTrace.ff st q 24 1=?1.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B:=(PhysicalGuard.read d st).
Lemma invert p e x : drives p 1 (VExprUniOp VUniNot e) ->
 ev d st e=value 1 (Z.b2z x) -> B (id p) (negb x).
Proof.
 intros D Y. apply (compute _ _ H _ _ _ _ _ _ D). unfold ev,RV.resize,RV.cast in *. cbn [evalExpr].
 rewrite Y. destruct x;reflexivity.
Qed.
Lemma disabled p ctl data :
 drives p 1 (VExprCond (ref ctl) (RV.lit 1 1) (ref data)) ->
 B (id ctl) false -> B (id data) false -> B (id p) false.
Proof.
 intros D A C. exact (proj2 (LoadLogic.mux _ _ H _ _ _ 1 _ _ _ _ 1 0 D ltac:(lia) A
    ltac:(split;[lia|reflexivity]) (ReadTree.good_bit _ _ _ _ C))).
Qed.
Lemma guarded p t m e b ext :
 routed d st -> member (row_at cells) t 1 -> member (row_at cells) m 1 -> StqRead.routed_input ext ->
 drives p 1 (VExprCond (ref t) (ref m) (ref b)) ->
 drives m 1 (VExprCond (ref t) (ref e) (ref ext)) ->
 B (id e) false -> B (id b) false -> B (id p) false.
Proof.
 intros R T M F L U X Y. pose proof (flagbit _ _ H _ T) as V.
 destruct (flag_of st t).
 - pose proof (Select.mux_value d st H _ _ _ _ _ _ _ 0 U ltac:(lia) ltac:(lia) V X (R _ _ _ F)) as A.
   exact (proj2 (LoadLogic.mux _ _ H _ _ _ 1 _ _ _ _ 0 0 L ltac:(lia) V
      (conj (A:=0<=0<2^1) ltac:(lia) A) (ReadTree.good_bit _ _ _ _ Y))).
 - exact (proj2 (LoadLogic.mux _ _ H _ _ _ 1 _ _ _ _ _ 0 L ltac:(lia) V
      (full d st H _ 1 ltac:(lia) M) (ReadTree.good_bit _ _ _ _ Y))).
Qed.
Local Opaque SqNextWbPins.ports.
Lemma notified q : 0<=q<64 -> B (id (done (route q))) (SqNextWb.notified st q).
Proof.
 intro Q. destruct (SqNextWbPins.valid _ Q) as (_&_&_&_&_&_&_&WD&_&_&_&_&AA&_).
 pose proof (SqNextWb.old _ _ H _ _ _ AA) as WE.
 pose proof (SqNextControl.sample d st H go 64 q ltac:(vm_compute;auto) Q ltac:(lia)) as S.
 apply (compute _ _ H _ _ _ _ _ _ WD). unfold ev,RV.resize,RV.cast,ref,node. cbn [evalExpr sfbits].
 unfold PhysicalGuard.read in WE. destruct S as [_ SC]. unfold ev in SC. unfold action. rewrite WE,SC.
 change (B (id (StqUpdate.old q 23)) (SqWbd.wbd st q)) in WE.
 unfold SqNextWb.notified,SqWbd.wbd,SqNextWb.completed.
 destruct (StqTrace.ff st q 23 1 =? 1),(grab st go q 1 =? 1);reflexivity.
Qed.
End Logic.
End StqFastTypeQPendingTools.
