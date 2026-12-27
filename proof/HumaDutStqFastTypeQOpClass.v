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
Module StqFastTypeQOpClass.
Import StqFastTypeQOwned StqFastTypeQOrigin StqFastTypeQOpLink StqFastTypeQSend StqFastTypeQRank StqFastTypeQDecoded StqFastTypeQIssue.
Definition fieldpin i:=nth i [(Pin 235512 848 871);(Pin 235547 848 906);(Pin 235582 848 941);(Pin 235617 848 976);(Pin 235652 848 1011);(Pin 235687 848 1046);(Pin 235722 848 1081);(Pin 235757 848 1116)] (Pin 0 0 0).
Lemma wiring st i : (i<8)%nat ->
 at_pin (fieldpin i) 7 /\ lane st i=word st (id (fieldpin i)) /\
 drives (notlr i) 1 (VExprBinOp VBinNEq (StqUpdate.slice (fieldpin i) 7 2 5) (RV.lit 5 2)).
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor|]);lia. Qed.
Lemma compare d st i : observed d st -> (i<8)%nat ->
 PhysicalGuard.read d st (id (notlr i)) (negb (cut (lane st i) 2 5=?2)).
Proof.
 intros H I. destruct (wiring st i I) as [A [X D]]. rewrite X.
 destruct (fragment d st H _ 7 2 5 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) A) as [B G].
 apply (compute _ _ H _ _ _ _ _ _ D). unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits].
 unfold ev in G. rewrite G. unfold grab in B |- *. set (v:=cut (word st (id (fieldpin i))) 2 5) in *.
 change (value 1 (Z.land ((Z.b2z (negb ((v mod 2^5)=?2)) mod 2) mod 2) 1) = value 1 (Z.b2z (negb (v=?2)))).
 rewrite (Z.mod_small _ _ B). destruct (v=?2);reflexivity.
Qed.
Theorem request d st i : observed d st -> RobEnqueue.active st i ->
 req st i = ((kind st i=?6) || ((kind st i=?18) && negb (cut (lane st i) 2 5=?2))).
Proof.
 intros H A. pose proof (proj1 A) as I.
 destruct (StqFastTypeQDecoded.checked _ I) as (T&_&_&E&R&_).
 destruct (StqFastTypeQIssue.checked _ I) as [F [B _]].
 pose proof (LdOwnerClass.eq5 _ _ H _ _ 6 T ltac:(lia) E) as X.
 pose proof (LdOwnerClass.eq5 _ _ H _ _ 18 T ltac:(lia) F) as Y.
 pose proof (Stq.conjunction _ _ H _ _ _ _ _ B Y (compare _ _ _ H I)) as Z0.
 pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ R X Z0) as Z1.
 unfold req. rewrite <- (proj2 (proj2 (proj2 (StqFastTypeQGrant.links _ I)))).
 rewrite (wanted d st H i I),(proj1 (proj1 (RobOffers.eligible d st H i I (proj2 A)))).
 rewrite (proj1 (StqFastTypeQDecoded.links _ _ I)). exact (ReadRoute.bit_value _ _ _ _ Z1).
Qed.
Theorem retired start env s j i h a b :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 (h<=i)%nat -> packet env s j h a b ->
 StqCommit.rob_store (fst (s j)) h =
 ((EdgeRetire.rob_valid (fst (s j)) h=?1) && req (fst (s a)) b).
Proof.
 intros L E D P. pose proof (StqFastTypeQOpAccess.funct _ _ _ _ _ _ _ _ L E D P) as U.
 destruct P as [C [_ [A [_ [X _]]]]].
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ a L ltac:(pose proof (proj1 C);lia))) as [d H].
 unfold StqCommit.rob_store,HumaStore.is_store. cbn [HumaStore.retire HumaStore.kind HumaStore.amo].
 rewrite (request _ _ _ H A),X,U. reflexivity.
Qed.
Theorem simple start env s j i h :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 RobHistory.redirects env s j -> StqFastTypeQPlain.no_atomic s j ->
 (h<=i)%nat -> StqCommit.rob_store (fst (s j)) h=true -> Npc.ty (fst (s j)) h=6.
Proof.
 intros L E R N D S0.
 destruct (StqFastTypeQOwned.selected _ _ _ _ _ _ L E R D) as [a [b [J P]]].
 pose proof (retired _ _ _ _ _ _ _ _ L E D P) as T.
 rewrite S0 in T. symmetry in T. apply andb_true_iff in T as [_ W].
 destruct P as [_ [_ [A [_ [X _]]]]]. pose proof (N _ _ J A W) as Y.
 unfold StqCommit.rob_store,HumaStore.is_store in S0. cbn [HumaStore.retire HumaStore.kind HumaStore.amo] in S0.
 rewrite !andb_true_iff,orb_true_iff,!andb_true_iff,!Z.eqb_eq in S0. intuition congruence.
Qed.
End StqFastTypeQOpClass.
