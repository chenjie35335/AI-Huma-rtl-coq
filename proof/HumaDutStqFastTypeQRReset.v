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
 HumaDutReclaim HumaDutCsrIrq HumaDutSqNextPins HumaDutLoadAddress HumaDutArbBus HumaDutStqTrace
 HumaDutReadRoute.
From Huma Require Import HumaDutSqCursor HumaDutStqUpdate HumaDutSqNextCert HumaDutStqDataForward HumaDutArbMarks HumaDutStqDataPath HumaDutRobDoneTally.
Import Stq StqWrite.
From Huma Require Import HumaDutNpcNextGates HumaDutNpcNextExpect HumaDutNpcNextCarry
 HumaDutNpcNextTable HumaDutNpcNextPort HumaDutWbRobCommit HumaDutSqNextWb HumaDutSqNextFields
 HumaDutSqNextEntries HumaDutRobDoneProgress.
From Huma Require Import HumaDutStqCommit HumaDutNpc HumaDutLdEnable HumaDutSqNextGeneration.

From Huma Require Import HumaDutLdOwnerClass HumaDutRobDoneOffers.

From Huma Require Import HumaDutMemReadyStore HumaDutMemReadyRing.


From Huma Require Import HumaDutStqArray.



From Huma Require Import HumaDutRobDoneDispatch.
From Huma Require Import HumaDutRobDoneSend.

From Huma Require HumaStoreChecker.

From Huma Require Import HumaDutSqNextWbPins HumaDutStqArray HumaDutStqRead HumaDutSqWbd HumaDutReadTree.



From Huma Require Import HumaDutRobDoneRecovery HumaDutRobDoneCapacity.
From Huma Require Import HumaDutNpcNextPacket HumaDutNpcDeepLaunch HumaDutNpcDeepRelay
 HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextDispatch.

From Huma Require Import HumaDutRobDoneStep HumaDutRobDoneOrigin HumaDutRobDoneSpan
 HumaDutRobDoneOccupancy HumaDutSqPrefix.
From Huma Require Import HumaDutStqFastTypeQRing HumaDutWbRobIngress.

From Huma Require Import HumaDutStqFastTypeQCredit HumaStore HumaDutSqGates.
From Huma Require Import HumaDutRobDoneSurvival.
From Huma Require Import HumaDutStqFastTypeQRInventory HumaDutStqFastTypeQStep.

From Huma Require Import HumaDutStqFastTypeQPop.
Module StqFastTypeQRReset.
Import StqFastTypeQCredit StqFastTypeQStep StqFastTypeQRInventory StqFastTypeQRing.
Lemma reset start env s t :
 DutTrace.legal start env s (S t) -> DutTrace.signal (env t) reset_n_id 1 0 ->
 total (fst (s (S t))).
Proof.
 intros L R.
 assert (F:Capture.ff 7 (Tap 247221 7 None 856 711) (Tap 279479 7 None 395 568)) by
   (vm_compute;repeat constructor;discriminate).
 assert (P:drives (Pin 279479 395 568) 7 (VExprCond (node 2) (node 117586) (RV.lit 7 0))) by
  (vm_compute;reflexivity).
 destruct (DutEdge.at_edge _ _ _ _ L) as [e [O U]].
 destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [X Y]]].
 set (st:=fst (s t)) in *.
 assert (I : rd d st 2 = value 1 (Z.b2z false)) by exact (eq_trans (X _ _ _ Retire.reset_row) (proj2 R)).
 assert (G:flag st PhysicalGuard.running=false).
 { destruct (Retire.reset_path _ _ false H I) as [_ Q0]. unfold flag,word. rewrite Q0. reflexivity. }
 assert (A:SqCursor.committed (fst (s (S t)))=0).
 { refine (eq_trans (Capture.capture _ _ _ O U _ _ _ F) _).
   pose proof (PhysicalPc.get d st H 117586 7 392 809 ltac:(vm_compute;auto)) as B.
   exact (Stq.result _ _ H _ _ _ _ P (proj2 (LoadLogic.mux _ _ H _ _ _ 7 _ _ _ false _ 0 P ltac:(lia) I B
     (conj (A:=0<=0<2^7) ltac:(lia) eq_refl)))). }
 pose proof (proj2 (StqFastTypeQStep.next _ _ _ _ L)) as Z0. fold st in Z0. rewrite G in Z0.
 unfold total. rewrite Z0,A,(RobOccupancy.on_trace _ _ _ _ false L R),zero. lia.
Qed.
Lemma room st : total st -> SqCursor.committed st<=64.
Proof.
 intros [B Y]. pose proof (RobTally.range (fun i=>store st (Z.of_nat i)) (Z.to_nat (Done.count st))).
 unfold prefix in *. lia.
Qed.
Lemma update start env s t :
 DutTrace.legal start env s (S t) -> DutTrace.signal (env t) reset_n_id 1 1 ->
 let st:=fst (s t) in let after:=fst (s (S t)) in total st ->
 kept st<=64 -> kept st=credit st+prefix after (Done.count after) -> total after.
Proof.
 intros L R st after T K W.
 pose proof (DutEdge.previous _ _ _ _ L) as O.
 destruct (Frame.at_edge _ _ _ _ O) as [d H].
 pose proof (WbRobCommit.running _ _ _ _ O R) as G. fold st in G.
 pose proof (proj2 (StqFastTypeQStep.next _ _ _ _ L)) as C. fold st after in C. rewrite G in C.
 pose proof (StqFastTypeQCredit.next _ _ _ _ L (room st T)) as X. cbv zeta in X. fold st after in X. rewrite G in X.
 destruct (PhysicalPc.get d st H 279553 3 119 187 ltac:(vm_compute;auto)) as [Y _]. fold (pop st) in Y.
 pose proof (StqFastTypeQPop.limit d st H).
 pose proof (RobTally.range (accept_i st) 8%nat) as I. fold (gain st) in I.
 pose proof (proj1 (RobTally.range (fun i=>store after (Z.of_nat i)) (Z.to_nat (Done.count after)))) as A.
 fold (prefix after (Done.count after)) in A.
 pose proof (room _ T). unfold credit in *. rewrite Z.mod_small in C by lia. unfold total. lia.
Qed.
End StqFastTypeQRReset.
