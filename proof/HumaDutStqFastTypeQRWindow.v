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
From Huma Require Import HumaDutStqFastTypeQCursor HumaDutStqCommit HumaDutNpc HumaDutLdEnable
 HumaDutSqNextGeneration.

From Huma Require Import HumaDutLdOwnerClass HumaDutRobDoneOffers.

From Huma Require Import HumaDutStqFastTypeQFree HumaDutMemReadyStore HumaDutMemReadyRing.


From Huma Require Import HumaDutStqArray.

From Huma Require Import HumaDutStqFastTypeQIdentity.

From Huma Require Import HumaDutRobDoneDispatch.
From Huma Require Import HumaDutRobDoneSend.

From Huma Require HumaStoreChecker.

From Huma Require Import HumaDutSqNextWbPins HumaDutStqArray HumaDutStqRead HumaDutSqWbd HumaDutReadTree.


From Huma Require Import HumaDutStqFastTypeQRewind.
From Huma Require Import HumaDutStqFastTypeQAck HumaDutRobDoneRecovery HumaDutRobDoneCapacity.
From Huma Require Import HumaDutStqFastTypeQFront HumaDutNpcNextPacket HumaDutNpcDeepLaunch HumaDutNpcDeepRelay
 HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextDispatch.

From Huma Require Import HumaDutRobDoneStep HumaDutRobDoneOrigin HumaDutRobDoneSpan
 HumaDutRobDoneOccupancy HumaDutSqPrefix.
From Huma Require Import HumaDutStqFastTypeQRing HumaDutWbRobIngress.

From Huma Require Import HumaDutStqFastTypeQCredit HumaStore HumaDutSqGates.
From Huma Require Import HumaDutRobDoneSurvival.
From Huma Require Import HumaDutStqFastTypeQRInventory HumaDutStqFastTypeQStep HumaDutStqFastTypeQFree.

From Huma Require Import HumaDutStqFastTypeQClamp HumaDutStqFastTypeQCursor.
From Huma Require Import HumaDutStqFastTypeQRReset.
From Huma Require Import HumaDutStqFastTypeQRShift HumaDutRobDoneGrant.
From Huma Require Import HumaDutIrqWindow.

From Huma Require Import HumaDutStqFastTypeQIdentity.

Module StqFastTypeQRWindow.
Import StqFastTypeQCredit StqFastTypeQStep StqFastTypeQRInventory StqFastTypeQRing RobOccupancy
 StqFastTypeQClamp StqFastTypeQFree StqFastTypeQIdentity.
Definition link st p x:=
 0<=x<Done.count st /\ store st x=true /\ stored st p=RobProgress.address st x /\
 delta st p=SqCursor.committed st+prefix st x.
Definition window st :=
 forall p,0<=p<64 -> StqFastTypeQAck.open_entry st p -> exists x,link st p x.
Lemma residents st : window st -> StqFastTypeQFront.residents st.
Proof.
 intros W p Q X. destruct (W _ Q X) as [x [B [_ [T _]]]].
 rewrite T. change (age st (idx st x)<Done.count st).
 unfold age,idx. rewrite Z2Nat.id by (pose proof (length st x);lia).
 unfold RobProgress.address. rewrite Zminus_mod_idemp_l,Z.add_simpl_l.
 assert (P:x mod 128<=x) by (apply Z.mod_le;lia). lia.
Qed.
Lemma live d st p : observed d st -> 0<=p<64 ->
 (MemReadyStore.live st p=true <-> delta st p<MemReadyRing.count st).
Proof. intros H Q. rewrite (MemReadyRing.membership _ _ H p Q),Z.ltb_lt. reflexivity. Qed.
Lemma rewind start env s t p :
 DutTrace.legal start env s (S t) -> DutTrace.signal (env t) reset_n_id 1 1 ->
 let st:=fst (s t) in let after:=fst (s (S t)) in
 total st -> total after -> gain st<=prefix st (Done.count st) ->
 0<=p<64 -> MemReadyStore.live after p=true ->
 delta st p=delta after p+pop st /\ delta st p<amount st /\
 SqCursor.committed after=SqCursor.committed st+gain st-pop st.
Proof.
 intros L R st after T U I Q X. pose proof (DutEdge.previous _ _ _ _ L) as O.
 destruct (Frame.at_edge _ _ _ _ O) as [d H]. destruct (Frame.at_edge _ _ _ _ L) as [e E].
 apply (live e after p E Q) in X. pose proof (WbRobCommit.running _ _ _ _ O R) as G. fold st in G.
 destruct (StqFastTypeQStep.next _ _ _ _ L) as [A N]. fold st after in A,N. rewrite G in A,N.
 pose proof (StqFastTypeQCredit.next _ _ _ _ L (StqFastTypeQRReset.room st T)) as Y.
 change (SqCursor.committed after=(if flag st PhysicalGuard.running then credit st-pop st else 0)) in Y.
 rewrite G in Y. unfold credit in Y. rewrite Z.min_r in Y by (destruct T;lia).
 pose proof (StqFastTypeQFree.limit d st H (proj1 T)) as V. fold (amount st) in V.
 assert (J:MemReadyRing.count after+pop st<=amount st).
 { destruct (flag st 89879) eqn:F.
   - pose proof (RobOccupancy.on_trace _ _ _ _ true L R) as C.
     change (Done.count after=update st) in C.
     rewrite (proj1 (RobCapacity.step d st H (proj1 (StqFastTypeQRShift.valid _ _ _ _ O R)))) in C.
     unfold RobCapacity.next_count in C. rewrite F in C. destruct U as [_ U]. rewrite C,zero in U.
     pose proof (RobTally.range (StqFastTypeQCursor.enabled st) 8%nat).
     destruct T. unfold amount,StqFastTypeQCursor.total,StqFastTypeQCursor.count. lia.
   - pose proof (StqFastTypeQRewind.reduced d st H (proj1 T) F) as B.
     destruct (PhysicalPc.get d st H 117545 7 786 49 ltac:(vm_compute;auto)) as [M _].
     destruct (PhysicalPc.get d st H 279553 3 119 187 ltac:(vm_compute;auto)) as [P _].
     fold (kept st) in M. fold (pop st) in P. destruct U as [D _].
     destruct (Z_lt_ge_dec (kept st-pop st) 0) as [Z0|Z0].
     + rewrite <- (Z.mod_add _ 1 128 ltac:(lia)),Z.mod_small in N by lia. lia.
     + rewrite Z.mod_small in N by lia. lia. }
 assert (P:0<=pop st) by exact (proj1 (proj1 (PhysicalPc.get d st H 279553 3 119 187 ltac:(vm_compute;auto)))).
 assert (B:delta st p=delta after p+pop st).
 { rewrite <- (Z.mod_small (delta after p+pop st) 64 ltac:(pose proof (Z.mod_pos_bound (p-SqCursor.head after) 64 ltac:(lia));unfold delta in *;lia)).
   unfold delta. rewrite A,Z.add_mod_idemp_l by lia.
   rewrite <- (Z.add_mod_idemp_l (p-_) (pop st) 64), Zminus_mod_idemp_r, Z.add_mod_idemp_l by lia. f_equal. lia. }
 lia.
Qed.
End StqFastTypeQRWindow.
